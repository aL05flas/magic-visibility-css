import urllib.request, socket, json, sys
socket.setdefaulttimeout(180)
URL = "https://axle.axiommath.ai/api/v1/check"
def check(code):
    body = json.dumps({"content": code, "environment": "lean-4.36.0"}).encode()
    req = urllib.request.Request(URL, data=body, method="POST",
                                 headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req) as r:
        return json.loads(r.read())
if __name__ == "__main__":
    src = open(sys.argv[1]).read()
    d = check(src)
    print("okay:", d["okay"])
    for m in d["lean_messages"]["errors"]: print("ERR:", m)
    for m in d["lean_messages"]["warnings"]: print("WARN:", m)
    for m in d["lean_messages"]["infos"]: print("INFO:", str(m)[:2000])
