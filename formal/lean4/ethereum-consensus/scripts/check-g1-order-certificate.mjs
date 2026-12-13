// Development-only arithmetic certificate check; never imported at runtime.
import {readFileSync} from 'node:fs';
const rows=[
  [
    "52435875175126190479447740508185965837690552500527637822603658699938581184513",
    [
      [
        2,
        32,
        5
      ],
      [
        906349,
        2,
        2
      ],
      [
        52437899,
        1,
        2
      ],
      [
        254760293,
        2,
        2
      ]
    ]
  ],
  [
    "906349",
    [
      [
        1607,
        1,
        2
      ]
    ]
  ],
  [
    "1607",
    [
      [
        73,
        1,
        2
      ]
    ]
  ],
  [
    "52437899",
    [
      [
        609743,
        1,
        2
      ]
    ]
  ],
  [
    "609743",
    [
      [
        449,
        1,
        2
      ],
      [
        97,
        1,
        2
      ]
    ]
  ],
  [
    "449",
    [
      [
        2,
        6,
        3
      ]
    ]
  ],
  [
    "254760293",
    [
      [
        63690073,
        1,
        2
      ]
    ]
  ],
  [
    "63690073",
    [
      [
        2653753,
        1,
        2
      ]
    ]
  ],
  [
    "2653753",
    [
      [
        110573,
        1,
        2
      ]
    ]
  ],
  [
    "110573",
    [
      [
        359,
        1,
        2
      ]
    ]
  ],
  [
    "359",
    [
      [
        179,
        1,
        2
      ]
    ]
  ],
  [
    "179",
    [
      [
        89,
        1,
        2
      ]
    ]
  ]
];
function check(source, rows){
 const root=BigInt("0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001");
 const m=source.match(/def order : Nat :=\s*(0x[0-9a-f]+)/);
 if(!m||BigInt(m[1])!==root)throw Error("source order");
 const pow=(a,e,n)=>{let x=1n;for(;e>0n;e>>=1n,a=a*a%n)if(e&1n)x=x*a%n;return x;};
 const pow2=(a,e,n)=>{let x=1n;for(const b of e.toString(2)){x=x*x%n;if(b==="1")x=x*a%n;}return x;};
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 function verify(rs,expected=root,wrong=false){
  if(rs[0]?.[0]!==String(expected))return null;
  const map=new Map(rs.map(([n,f])=>[BigInt(n),f]));if(map.size!==rs.length)return null;
  const visited=new Set(),leaves=new Set();let pairs=0,trials=0;
  function walk(n){
   if(n<2n)return false;
   if(n<=100n){if(map.has(n))return false;if(leaves.has(n))return true;for(let d=2n;d*d<=n;d++){trials++;if(n%d===0n)return false;}leaves.add(n);return true;}
   if(visited.has(n))return true;
   const fs=map.get(n);if(!fs?.length)return false;
   const used=new Set();let F=1n;
   for(const [q0,e0,a0] of fs){const q=BigInt(q0),e=BigInt(e0),a=BigInt(a0);
    if(q<2n||q>=n||e<1n||e>255n||a<2n||a>=n||used.has(q)||!walk(q))return false;
    used.add(q);F*=q**e;if((n-1n)%q!==0n)return false;
    const k=wrong?n-1n:(n-1n)/q,x=pow(a,n-1n,n),y=pow(a,k,n);
    if(x!==pow2(a,n-1n,n)||y!==pow2(a,k,n)||x!==1n||gcd(y+n-1n,n)!==1n)return false;
    pairs++;
   }
   if((n-1n)%F!==0n||F*F<=n)return false;visited.add(n);return true;
  }
  return walk(expected)&&visited.size===map.size?{nodes:visited.size,leaves:[...leaves].map(String),pairs,trials}:null;
 }
 const good=verify(rows);if(!good)throw Error("certificate rejected");let controls=0;
 function reject(r,expected=root,wrong=false){if(verify(r,expected,wrong))throw Error("mutation accepted");controls++;}
 for(let i=0;i<rows.length;i++){reject(rows.filter((_,j)=>i!==j));for(let j=0;j<rows[i][1].length;j++)for(const [f,v] of [[0,4],[1,0],[2,1]]){const copy=JSON.parse(JSON.stringify(rows));copy[i][1][j][f]=v;reject(copy);}}
 reject(rows,root+2n);reject(rows,root,true);reject([...rows,["101",[[5,2,2]]]]);
 let F=1n;for(const [q,e] of rows[0][1])F*=BigInt(q)**BigInt(e);
 return {...good,controls,F:String(F),Fbits:F.toString(2).length};
}
console.log(JSON.stringify(check(readFileSync(new URL('../G1PublicKey.lean',import.meta.url),'utf8'),rows)));
