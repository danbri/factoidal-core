# Server side of tests/http2/run-differential.sh (Python h2 as a test oracle).
import sys, h2.connection, h2.config, h2.events
cfg=h2.config.H2Configuration(client_side=False, header_encoding='utf-8')
c=h2.connection.H2Connection(config=cfg); c.initiate_connection()
out=[c.data_to_send()]
data=bytes.fromhex(open("client1.hex").read().strip())
evs=c.receive_data(data)
got=0; hdrs=None; ended=False
for e in evs:
    if isinstance(e,h2.events.RequestReceived): hdrs=e.headers
    if isinstance(e,h2.events.DataReceived): got+=len(e.data); c.acknowledge_received_data(e.flow_controlled_length,e.stream_id)
    if isinstance(e,h2.events.StreamEnded): ended=True
print("server got headers",hdrs,"data",got,"ended",ended,file=sys.stderr)
out.append(c.data_to_send())
# respond (even before body is complete, h2 allows)
c.send_headers(1,[(":status","200"),("content-type","text/plain"),("x-got",str(got))])
[c.send_data(1,b"z"*n,end_stream=(i==2)) for i,n in enumerate([16384,16384,7232])]
out.append(c.data_to_send())
open("server1.hex","w").write("\n".join(o.hex() for o in out if o)+"\n")
import os
if os.path.exists("client2.txt"):
    more=bytes.fromhex(open("client2.txt").read().split("\n")[1].strip())
    evs=c.receive_data(more)
    print("second read events",[type(e).__name__ for e in evs], sum(len(e.data) for e in evs if isinstance(e,h2.events.DataReceived)),file=sys.stderr)
