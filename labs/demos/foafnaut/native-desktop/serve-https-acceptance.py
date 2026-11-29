#!/usr/bin/env python3
"""Serve the controlled navigation fixture using the supplied TLS certificate."""

import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import ssl


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("address")
    parser.add_argument("certificate")
    parser.add_argument("key")
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent / "fixtures" / "https-acceptance"
    handler = partial(SimpleHTTPRequestHandler, directory=directory)
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.load_cert_chain(args.certificate, args.key)
    with ThreadingHTTPServer((args.address, 8443), handler) as server:
        server.socket = context.wrap_socket(server.socket, server_side=True)
        print("Ready", flush=True)
        server.serve_forever()


if __name__ == "__main__":
    main()
