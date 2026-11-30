import HistBag
import paircert.Merge00
import paircert.Merge01
import paircert.Merge02
import paircert.Merge03
import paircert.Merge04
import paircert.Merge05
import paircert.Merge06
import paircert.Merge07
import paircert.Merge08
import paircert.Merge09
import paircert.Merge10
import paircert.Merge11
import paircert.Merge12
import paircert.Merge13
import paircert.Merge14
import paircert.Merge15
import paircert.Merge16
import paircert.Merge17
import paircert.Merge18
import paircert.Merge19
import paircert.Merge20
import paircert.Merge21
import paircert.Merge22
import paircert.Merge23
import paircert.Merge24
import paircert.Merge25
import paircert.Merge26
import paircert.Merge27
import paircert.Merge28
import paircert.Merge29
import paircert.Merge30
import paircert.Merge31
import paircert.Merge32
import paircert.Merge33
import paircert.Merge34
import paircert.Merge35
import paircert.Merge36
import paircert.Merge37
import paircert.Merge38
import paircert.Merge39
import paircert.Merge40
import paircert.Merge41
import paircert.Merge42
import paircert.Merge43
import paircert.Merge44
namespace HardinPairEvent
open HistAudit
def bag0 : Bag event := bag bits0 length0
def bag1 : Bag event := bag bits1 length1
def bag2 : Bag event := bag bits2 length2
def bag3 : Bag event := bag bits3 length3
def bag4 : Bag event := bag bits4 length4
def bag5 : Bag event := bag bits5 length5
def bag6 : Bag event := bag bits6 length6
def bag7 : Bag event := bag bits7 length7
def bag8 : Bag event := bag bits8 length8
def bag9 : Bag event := bag bits9 length9
def bag10 : Bag event := bag bits10 length10
def bag11 : Bag event := bag bits11 length11
def bag12 : Bag event := bag bits12 length12
def bag13 : Bag event := bag bits13 length13
def bag14 : Bag event := bag bits14 length14
def bag15 : Bag event := bag bits15 length15
def bag16 : Bag event := bag bits16 length16
def bag17 : Bag event := bag bits17 length17
def bag18 : Bag event := bag bits18 length18
def bag19 : Bag event := bag bits19 length19
def bag20 : Bag event := bag bits20 length20
def bag21 : Bag event := bag bits21 length21
def bag22 : Bag event := bag bits22 length22
def bag23 : Bag event := bag bits23 length23
def bag24 : Bag event := bag bits24 length24
def bag25 : Bag event := bag bits25 length25
def bag26 : Bag event := bag bits26 length26
def bag27 : Bag event := bag bits27 length27
def bag28 : Bag event := bag bits28 length28
def bag29 : Bag event := bag bits29 length29
def bag30 : Bag event := bag bits30 length30
def bag31 : Bag event := bag bits31 length31
def bag32 : Bag event := bag bits32 length32
def bag33 : Bag event := bag bits33 length33
def bag34 : Bag event := bag bits34 length34
def bag35 : Bag event := bag bits35 length35
def bag36 : Bag event := bag bits36 length36
def bag37 : Bag event := bag bits37 length37
def bag38 : Bag event := bag bits38 length38
def bag39 : Bag event := bag bits39 length39
def bag40 : Bag event := bag bits40 length40
def bag41 : Bag event := bag bits41 length41
def bag42 : Bag event := bag bits42 length42
def bag43 : Bag event := bag bits43 length43
def bag44 : Bag event := bag bits44 length44
def joined : Bag event := (((((bag0).join (bag1)).join ((bag2).join ((bag3).join (bag4)))).join (((bag5).join ((bag6).join (bag7))).join ((bag8).join ((bag9).join (bag10))))).join ((((bag11).join (bag12)).join ((bag13).join ((bag14).join (bag15)))).join (((bag16).join ((bag17).join (bag18))).join ((bag19).join ((bag20).join (bag21)))))).join (((((bag22).join (bag23)).join ((bag24).join ((bag25).join (bag26)))).join (((bag27).join ((bag28).join (bag29))).join ((bag30).join ((bag31).join (bag32))))).join ((((bag33).join ((bag34).join (bag35))).join ((bag36).join ((bag37).join (bag38)))).join (((bag39).join ((bag40).join (bag41))).join ((bag42).join ((bag43).join (bag44))))))
def merged := joined.bs
theorem numeric (n : ℕ) (f : ℕ → ℤ) : HistFold.eval f (numericTerms n merged) =
    ((List.range 18950).map (fun i => (event i).value n f)).sum := by
  apply joined.sound
  · decide +kernel
  · decide +kernel
end HardinPairEvent
#print axioms HardinPairEvent.numeric
