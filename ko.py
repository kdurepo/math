(GOAL COMPLEXITY)
(STARTTERM (FUNCTIONSYMBOLS start))
(VAR n m i b s r q)

(RULES

  start(n,m,i,b,s,r,q) ->
    encode(n,4*n,0,n*n,4*n,0,0)
    :|: n >= 1

  encode(n,m,i,b,s,r,q) ->
    encode(n,m,i,b,s-1,r,q)
    :|: s > 0

  encode(n,m,i,b,s,r,q) ->
    simplify(n,m,i,b,m,0,0)
    :|: s <= 0

  simplify(n,m,i,b,s,r,q) ->
    simplify(n,m,i,b,s-1,r,q)
    :|: s > 0

  simplify(n,m,i,b,s,r,q) ->
    simplify(n,m,i,b,m,r+1,q)
    :|: s <= 0 && r < n

  simplify(n,m,i,b,s,r,q) ->
    select(n,m,i,b,n,0,0)
    :|: s <= 0

  select(n,m,i,b,s,r,q) ->
    select(n,m,i,b,s-1,r,q)
    :|: s > 0

  select(n,m,i,b,s,r,q) ->
    scan(n,m,i,b,m,0,0)
    :|: s <= 0 && i < n && b > 0

  scan(n,m,i,b,s,r,q) ->
    scan(n,m,i,b,s-1,r,q)
    :|: s > 0

  scan(n,m,i,b,s,r,q) ->
    resolve(n,m,i+1,b-q,q,0,q)
    :|: s <= 0 && q >= 1 && q <= b

  resolve(n,m,i,b,s,r,q) ->
    resolve(n,m+1,i,b,s-1,r,q)
    :|: s > 0

  resolve(n,m,i,b,s,r,q) ->
    simplify(n,m,i,b,m,0,0)
    :|: s <= 0

  select(n,m,i,b,s,r,q) ->
    output(n,m,i,b,m,0,0)
    :|: s <= 0

  output(n,m,i,b,s,r,q) ->
    output(n,m,i,b,s-1,r,q)
    :|: s > 0

)