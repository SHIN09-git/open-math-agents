\\ Independent enumeration of every odd base and every prime exponent >= 11.
verify(bound) = {
  my(bases = 0, tests = 0, hits = 0, endpoint = bound + 2);
  forprime(e = 11, logint(endpoint, 3),
    forstep(u = 3, sqrtnint(endpoint, e), 2,
      my(value = u^e);
      bases++;
      forstep(delta = -2, 2, 4,
        my(other = value + delta, smaller = min(value, other));
        if(smaller >= 10^6 && smaller <= bound,
          tests++;
          if(ispower(other), hits++; print([u, e, delta]))
        )
      )
    )
  );
  print([bases, tests, hits]);
  if(hits, error("perfect-power neighbour"))
};
iferr(verify(10^80); print("COMPLETE"), err, print(err); quit(1));
quit(0);
