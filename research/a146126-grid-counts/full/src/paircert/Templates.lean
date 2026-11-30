import PairCensus
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def small0 : Animal := {(0,0),(0,1)}
def small1 : Animal := {(0,0),(1,0)}
def small2 : Animal := {(0,0),(0,1),(0,2)}
def small3 : Animal := {(0,0),(0,1),(1,0)}
def small4 : Animal := {(0,0),(0,1),(1,1)}
def small5 : Animal := {(0,0),(1,0),(1,1)}
def small6 : Animal := {(0,0),(1,0),(2,0)}
def small7 : Animal := {(0,1),(1,0),(1,1)}
def smallList : List Animal := [small0,small1,small2,small3,small4,small5,small6,small7]
theorem smallList_nodup : smallList.Nodup := by decide +kernel
theorem smallList_covers : smallList.toFinset = smallTemplates := by decide +kernel
end HardinPairMargin
