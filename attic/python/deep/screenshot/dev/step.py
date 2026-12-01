#!/usr/bin/env python3
# step.py <Script.sml> <theorem> <outdir>: stepped tactic file, one e() per top-level tactic
import sys,re
f,name,S=sys.argv[1:4]
s=open(f).read()
m=re.search(r'^Theorem '+re.escape(name)+r'(\[[^\]]*\])?:\n(.*?)\nProof\n(.*?)\nQED',s,re.S|re.M)
line=s[:m.start()].count('\n')+1
body=m.group(3)
# split at depth 0 on '>>' and '>-'
parts=[];cur='';d=0;i=0;inq=False
while i<len(body):
    c=body[i]
    if c=='`': inq=not inq
    if not inq:
        if c in '([': d+=1
        if c in ')]': d-=1
        if d==0 and body[i:i+2] in ('>>','>-'):
            parts.append(cur.strip()); cur=''; i+=2; continue
    cur+=c; i+=1
parts.append(cur.strip())
out=f"{S}/st-{name}.sml"
with open(out,'w') as o:
    o.write("g `"+m.group(2)+"`;\n")
    for k,p in enumerate(parts):
        o.write(f'val _ = print "\\n@@STEP {k}\\n";\ne ('+p+');\n')
    o.write('val _ = print "\\n@@END\\n";\np();\n')
print(line,out)
