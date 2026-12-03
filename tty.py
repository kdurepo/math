(GOAL COMPLEXITY)
(STARTTERM (FUNCTIONSYMBOLS start))
(VAR n m b a i j q k)
(RULES
    start(n,m,b) -> init(n,m,b,m)
        :|: n >= 0 && m >= 0 && b >= 0

    init(n,m,b,a) -> init(n,m,b,a-1)
        :|: a > 0

    init(n,m,b,a) -> outer(n,b,n)
        :|: a <= 0

    outer(n,b,i) -> inner(n,b,i,n)
        :|: i > 0

    inner(n,b,i,j) -> inner(n,b,i,j-1)
        :|: j > 0

    inner(n,b,i,j) -> budget(n,b,i,i)
        :|: j <= 0 && i <= b

    inner(n,b,i,j) -> budget(n,b,i,b)
        :|: j <= 0 && i > b

    budget(n,b,i,q) -> budget(n,b-1,i,q-1)
        :|: q > 0 && b > 0

    budget(n,b,i,q) -> outer(n,b,i-1)
        :|: q <= 0

    budget(n,b,i,q) -> outer(n,b,i-1)
        :|: b <= 0

    outer(n,b,i) -> finish(n,n)
        :|: i <= 0

    finish(n,k) -> finish(n,k-1)
        :|: k > 0

    finish(n,k) -> done()
        :|: k <= 0
)