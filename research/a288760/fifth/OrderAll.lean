import CheckOrder00
import CheckOrder01
import CheckOrder02
import CheckOrder03
import CheckOrder04
import CheckOrder05
import CheckOrder06
import CheckOrder07
import CheckOrder08
import CheckOrder09
namespace Reachable.Natural.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem ordered_all (i : ℕ) (hi : i < 37760) : good i = true := by
  by_cases h37 : i < 18944
  · by_cases h18 : i < 9216
    · by_cases h9 : i < 4608
      · by_cases h4 : i < 2048
        · by_cases h2 : i < 1024
          · by_cases h1 : i < 512
            · exact order0 i (by omega) (by omega)
            · exact order1 i (by omega) (by omega)
          · by_cases h3 : i < 1536
            · exact order2 i (by omega) (by omega)
            · exact order3 i (by omega) (by omega)
        · by_cases h6 : i < 3072
          · by_cases h5 : i < 2560
            · exact order4 i (by omega) (by omega)
            · exact order5 i (by omega) (by omega)
          · by_cases h7 : i < 3584
            · exact order6 i (by omega) (by omega)
            · by_cases h8 : i < 4096
              · exact order7 i (by omega) (by omega)
              · exact order8 i (by omega) (by omega)
      · by_cases h13 : i < 6656
        · by_cases h11 : i < 5632
          · by_cases h10 : i < 5120
            · exact order9 i (by omega) (by omega)
            · exact order10 i (by omega) (by omega)
          · by_cases h12 : i < 6144
            · exact order11 i (by omega) (by omega)
            · exact order12 i (by omega) (by omega)
        · by_cases h15 : i < 7680
          · by_cases h14 : i < 7168
            · exact order13 i (by omega) (by omega)
            · exact order14 i (by omega) (by omega)
          · by_cases h16 : i < 8192
            · exact order15 i (by omega) (by omega)
            · by_cases h17 : i < 8704
              · exact order16 i (by omega) (by omega)
              · exact order17 i (by omega) (by omega)
    · by_cases h27 : i < 13824
      · by_cases h22 : i < 11264
        · by_cases h20 : i < 10240
          · by_cases h19 : i < 9728
            · exact order18 i (by omega) (by omega)
            · exact order19 i (by omega) (by omega)
          · by_cases h21 : i < 10752
            · exact order20 i (by omega) (by omega)
            · exact order21 i (by omega) (by omega)
        · by_cases h24 : i < 12288
          · by_cases h23 : i < 11776
            · exact order22 i (by omega) (by omega)
            · exact order23 i (by omega) (by omega)
          · by_cases h25 : i < 12800
            · exact order24 i (by omega) (by omega)
            · by_cases h26 : i < 13312
              · exact order25 i (by omega) (by omega)
              · exact order26 i (by omega) (by omega)
      · by_cases h32 : i < 16384
        · by_cases h29 : i < 14848
          · by_cases h28 : i < 14336
            · exact order27 i (by omega) (by omega)
            · exact order28 i (by omega) (by omega)
          · by_cases h30 : i < 15360
            · exact order29 i (by omega) (by omega)
            · by_cases h31 : i < 15872
              · exact order30 i (by omega) (by omega)
              · exact order31 i (by omega) (by omega)
        · by_cases h34 : i < 17408
          · by_cases h33 : i < 16896
            · exact order32 i (by omega) (by omega)
            · exact order33 i (by omega) (by omega)
          · by_cases h35 : i < 17920
            · exact order34 i (by omega) (by omega)
            · by_cases h36 : i < 18432
              · exact order35 i (by omega) (by omega)
              · exact order36 i (by omega) (by omega)
  · by_cases h55 : i < 28160
    · by_cases h46 : i < 23552
      · by_cases h41 : i < 20992
        · by_cases h39 : i < 19968
          · by_cases h38 : i < 19456
            · exact order37 i (by omega) (by omega)
            · exact order38 i (by omega) (by omega)
          · by_cases h40 : i < 20480
            · exact order39 i (by omega) (by omega)
            · exact order40 i (by omega) (by omega)
        · by_cases h43 : i < 22016
          · by_cases h42 : i < 21504
            · exact order41 i (by omega) (by omega)
            · exact order42 i (by omega) (by omega)
          · by_cases h44 : i < 22528
            · exact order43 i (by omega) (by omega)
            · by_cases h45 : i < 23040
              · exact order44 i (by omega) (by omega)
              · exact order45 i (by omega) (by omega)
      · by_cases h50 : i < 25600
        · by_cases h48 : i < 24576
          · by_cases h47 : i < 24064
            · exact order46 i (by omega) (by omega)
            · exact order47 i (by omega) (by omega)
          · by_cases h49 : i < 25088
            · exact order48 i (by omega) (by omega)
            · exact order49 i (by omega) (by omega)
        · by_cases h52 : i < 26624
          · by_cases h51 : i < 26112
            · exact order50 i (by omega) (by omega)
            · exact order51 i (by omega) (by omega)
          · by_cases h53 : i < 27136
            · exact order52 i (by omega) (by omega)
            · by_cases h54 : i < 27648
              · exact order53 i (by omega) (by omega)
              · exact order54 i (by omega) (by omega)
    · by_cases h64 : i < 32768
      · by_cases h59 : i < 30208
        · by_cases h57 : i < 29184
          · by_cases h56 : i < 28672
            · exact order55 i (by omega) (by omega)
            · exact order56 i (by omega) (by omega)
          · by_cases h58 : i < 29696
            · exact order57 i (by omega) (by omega)
            · exact order58 i (by omega) (by omega)
        · by_cases h61 : i < 31232
          · by_cases h60 : i < 30720
            · exact order59 i (by omega) (by omega)
            · exact order60 i (by omega) (by omega)
          · by_cases h62 : i < 31744
            · exact order61 i (by omega) (by omega)
            · by_cases h63 : i < 32256
              · exact order62 i (by omega) (by omega)
              · exact order63 i (by omega) (by omega)
      · by_cases h69 : i < 35328
        · by_cases h66 : i < 33792
          · by_cases h65 : i < 33280
            · exact order64 i (by omega) (by omega)
            · exact order65 i (by omega) (by omega)
          · by_cases h67 : i < 34304
            · exact order66 i (by omega) (by omega)
            · by_cases h68 : i < 34816
              · exact order67 i (by omega) (by omega)
              · exact order68 i (by omega) (by omega)
        · by_cases h71 : i < 36352
          · by_cases h70 : i < 35840
            · exact order69 i (by omega) (by omega)
            · exact order70 i (by omega) (by omega)
          · by_cases h72 : i < 36864
            · exact order71 i (by omega) (by omega)
            · by_cases h73 : i < 37376
              · exact order72 i (by omega) (by omega)
              · exact order73 i (by omega) (by omega)
end Reachable.Natural.Cert
