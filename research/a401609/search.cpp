#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <algorithm>

int main(int argc, char **argv) {
  if (argc != 3) return 2;
  const int low = std::stoi(argv[1]), high = std::stoi(argv[2]);
  constexpr int limit = 80000;
  if (low < 2 || high < low) return 2;
  std::vector<bool> prime(limit+1,true), squarefree(limit+1,true);
  std::vector<int> primes;
  for (int p=2;p<=limit;++p) if (prime[p]) {
    primes.push_back(p);
    if (p<=limit/p) {
      for (int j=p*p;j<=limit;j+=p) prime[j]=false;
      for (int j=p*p;j<=limit;j+=p*p) squarefree[j]=false;
    }
  }
  if (high > static_cast<int>(primes.size())) return 2;
  mpz_class P=1,wheel=1;
  for (int p:primes) wheel *= p;
  for (int n=1;n<=high;++n) {
    int p=primes[n-1]; P*=p;
    if (n<low) continue;
    int tested=0, survived=0, hit=0;
    for (int d=1;d<p;++d) if (squarefree[d]) {
      ++tested;
      mpz_class r=P/d-d;
      if (r<=limit) {
        if (r>=2 && prime[r.get_ui()]) {hit=d;break;}
        continue;
      }
      mpz_class gcd;
      mpz_gcd(gcd.get_mpz_t(),r.get_mpz_t(),wheel.get_mpz_t());
      if (gcd!=1) continue;
      ++survived;
      if (mpz_probab_prime_p(r.get_mpz_t(),16)>0) {hit=d;break;}
    }
    std::cout << n << ' ' << p << ' ' << hit << ' ' << tested << ' ' << survived << std::endl;
  }
}
