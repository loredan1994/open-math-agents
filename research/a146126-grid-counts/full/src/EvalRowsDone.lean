import EvalAllSix
import Mathlib.Tactic
namespace EvalAllSix
open GridCRTData
private theorem rows_at {start len j : Nat} (h : (List.range' start len).all rowCheck = true)
    (lo : start ≤ j) (hi : j < start + len) : rowCheck j = true :=
  List.all_eq_true.mp h _ (List.mem_range'_1.mpr ⟨lo,hi⟩)
theorem all_rows (j : Nat) (hj : j<9604) : rowCheck j = true := by
  by_cases h0 : j < 180
  · exact rows_at rows_0 (by omega) (by omega)
  by_cases h180 : j < 360
  · exact rows_at rows_180 (by omega) (by omega)
  by_cases h360 : j < 540
  · exact rows_at rows_360 (by omega) (by omega)
  by_cases h540 : j < 720
  · exact rows_at rows_540 (by omega) (by omega)
  by_cases h720 : j < 900
  · exact rows_at rows_720 (by omega) (by omega)
  by_cases h900 : j < 1080
  · exact rows_at rows_900 (by omega) (by omega)
  by_cases h1080 : j < 1260
  · exact rows_at rows_1080 (by omega) (by omega)
  by_cases h1260 : j < 1440
  · exact rows_at rows_1260 (by omega) (by omega)
  by_cases h1440 : j < 1620
  · exact rows_at rows_1440 (by omega) (by omega)
  by_cases h1620 : j < 1800
  · exact rows_at rows_1620 (by omega) (by omega)
  by_cases h1800 : j < 1980
  · exact rows_at rows_1800 (by omega) (by omega)
  by_cases h1980 : j < 2160
  · exact rows_at rows_1980 (by omega) (by omega)
  by_cases h2160 : j < 2340
  · exact rows_at rows_2160 (by omega) (by omega)
  by_cases h2340 : j < 2520
  · exact rows_at rows_2340 (by omega) (by omega)
  by_cases h2520 : j < 2700
  · exact rows_at rows_2520 (by omega) (by omega)
  by_cases h2700 : j < 2880
  · exact rows_at rows_2700 (by omega) (by omega)
  by_cases h2880 : j < 3060
  · exact rows_at rows_2880 (by omega) (by omega)
  by_cases h3060 : j < 3240
  · exact rows_at rows_3060 (by omega) (by omega)
  by_cases h3240 : j < 3420
  · exact rows_at rows_3240 (by omega) (by omega)
  by_cases h3420 : j < 3600
  · exact rows_at rows_3420 (by omega) (by omega)
  by_cases h3600 : j < 3780
  · exact rows_at rows_3600 (by omega) (by omega)
  by_cases h3780 : j < 3960
  · exact rows_at rows_3780 (by omega) (by omega)
  by_cases h3960 : j < 4140
  · exact rows_at rows_3960 (by omega) (by omega)
  by_cases h4140 : j < 4320
  · exact rows_at rows_4140 (by omega) (by omega)
  by_cases h4320 : j < 4500
  · exact rows_at rows_4320 (by omega) (by omega)
  by_cases h4500 : j < 4680
  · exact rows_at rows_4500 (by omega) (by omega)
  by_cases h4680 : j < 4860
  · exact rows_at rows_4680 (by omega) (by omega)
  by_cases h4860 : j < 5040
  · exact rows_at rows_4860 (by omega) (by omega)
  by_cases h5040 : j < 5220
  · exact rows_at rows_5040 (by omega) (by omega)
  by_cases h5220 : j < 5400
  · exact rows_at rows_5220 (by omega) (by omega)
  by_cases h5400 : j < 5580
  · exact rows_at rows_5400 (by omega) (by omega)
  by_cases h5580 : j < 5760
  · exact rows_at rows_5580 (by omega) (by omega)
  by_cases h5760 : j < 5940
  · exact rows_at rows_5760 (by omega) (by omega)
  by_cases h5940 : j < 6120
  · exact rows_at rows_5940 (by omega) (by omega)
  by_cases h6120 : j < 6300
  · exact rows_at rows_6120 (by omega) (by omega)
  by_cases h6300 : j < 6480
  · exact rows_at rows_6300 (by omega) (by omega)
  by_cases h6480 : j < 6660
  · exact rows_at rows_6480 (by omega) (by omega)
  by_cases h6660 : j < 6840
  · exact rows_at rows_6660 (by omega) (by omega)
  by_cases h6840 : j < 7020
  · exact rows_at rows_6840 (by omega) (by omega)
  by_cases h7020 : j < 7200
  · exact rows_at rows_7020 (by omega) (by omega)
  by_cases h7200 : j < 7380
  · exact rows_at rows_7200 (by omega) (by omega)
  by_cases h7380 : j < 7560
  · exact rows_at rows_7380 (by omega) (by omega)
  by_cases h7560 : j < 7740
  · exact rows_at rows_7560 (by omega) (by omega)
  by_cases h7740 : j < 7920
  · exact rows_at rows_7740 (by omega) (by omega)
  by_cases h7920 : j < 8100
  · exact rows_at rows_7920 (by omega) (by omega)
  by_cases h8100 : j < 8280
  · exact rows_at rows_8100 (by omega) (by omega)
  by_cases h8280 : j < 8460
  · exact rows_at rows_8280 (by omega) (by omega)
  by_cases h8460 : j < 8640
  · exact rows_at rows_8460 (by omega) (by omega)
  by_cases h8640 : j < 8820
  · exact rows_at rows_8640 (by omega) (by omega)
  by_cases h8820 : j < 9000
  · exact rows_at rows_8820 (by omega) (by omega)
  by_cases h9000 : j < 9180
  · exact rows_at rows_9000 (by omega) (by omega)
  by_cases h9180 : j < 9360
  · exact rows_at rows_9180 (by omega) (by omega)
  by_cases h9360 : j < 9540
  · exact rows_at rows_9360 (by omega) (by omega)
  exact rows_at rows_9540 (by omega) (by omega)
#print axioms all_rows
end EvalAllSix
