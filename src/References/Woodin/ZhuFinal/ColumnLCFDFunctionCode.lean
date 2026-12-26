import ColumnLCFDProxyLong
import ColumnLCFDSubsetReflection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCFunctionTest / lcFunctionTest_m (w R δ F h A) in M using Z,I,Z.1 :=
  ⟪∀r,r∈A↔r∈R∧∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧∃i∈δ,∃j∈δ,
    rd_entry0_sat_l(x,i,F)∧rd_entry0_sat_l(y,j,F)∧rd_entry0_sat_l(i,j,h)⟫

set_predicate LCFunctionRow / lcFunctionRow_m (w R δ F U e i j) in M using Z,I,Z.1 :=
  ⟪i∈δ∧j∈δ∧∃r∈R,rd_entry0_sat_l(e,r,U)∧∃x∈R,∃y∈R,
    GhSplit(w,r,x,y)∧rd_entry0_sat_l(x,i,F)∧rd_entry0_sat_l(y,j,F)⟫

set_predicate LCDecodedFunction / lcDecodedFunction_m (w R δ F U e h) in M using C,Z,I,Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,δ,δ)∧∀i j,
    rd_entry0_sat_l(i,j,h)↔LCFunctionRow(w,R,δ,F,U,e,i,j)⟫

theorem function_test_exists (w R δ F h:M.Domain):
    ∃A,LCFunctionTest C w R δ F h A:=by
  obtainₛ A,ar:=⟪r∈R | ∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧∃i∈δ,∃j∈δ,
    rd_entry0_sat_l(x,i,F)∧rd_entry0_sat_l(y,j,F)∧rd_entry0_sat_l(i,j,h)⟫
  exact ⟨A,ar⟩

include C in
theorem function_test_hit {w R δ F G h A:M.Domain}
    (real:Baire_d I w R)
    (onto:∀i,M.mem i δ→∃x,M.mem x R∧Rd_entry_d x i F)
    (hf:M.IsSetFunctionFromTo I h δ δ)
    (gc:VpPairNorm Z w R δ F G)
    (test:LCFunctionTest C w R δ F h A):
    ∀i,M.mem i δ→∃r,M.mem r R∧M.mem r A∧Rd_entry_d r i G:=by
  intro i id'
  obtain ⟨j,jd,ij⟩:=hf.2.2 i id'
  obtain ⟨x,xr,xi⟩:=onto i id'
  obtain ⟨y,yr,yj⟩:=onto j jd
  obtain ⟨r,rr,spl⟩:=gh_split_pair Z real xr yr
  exact ⟨r,rr,(test r).mpr ⟨rr,x,xr,y,yr,spl,i,id',j,jd,xi,yj,ij⟩,
    (gc.2 r i).mpr ⟨rr,id',x,xr,y,yr,spl,xi⟩⟩

include C in
theorem function_row_safe {w R κ δ F F' U U' e h A i j:M.Domain}
    (real:Baire_d I w R)
    (ff:M.IsSetFunction I F)
    (fs:∀x i,Rd_entry_d x i F'→Rd_entry_d x i F)
    (us:∀e r,Rd_entry_d e r U'→Rd_entry_d e r U)
    (test:LCFunctionTest C w R κ F h A)
    (safe:GhSafe (M:=M) R U A e)
    (row:LCFunctionRow C w R δ F' U' e i j):Rd_entry_d i j h:=by
  obtain ⟨_,_,r,rr,er,x,xr,y,yr,spl,xi,yj⟩:=row
  obtain ⟨_,x',_,y',_,spl',i',_,j',_,xi',yj',ij⟩:=(test r).mp (safe r rr (us e r er))
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl spl'
  obtain rfl:=ff.2 x i i' (fs x i xi) xi'
  obtain rfl:=ff.2 y j j' (fs y j yj) yj'
  exact ij

include C in
theorem function_code_original_decode {w R δ F G U e h A:M.Domain}
    (real:Baire_d I w R)
    (ff:M.IsSetFunction I F)
    (hf:M.IsSetFunctionFromTo I h δ δ)
    (gc:VpPairNorm Z w R δ F G)
    (test:LCFunctionTest C w R δ F h A)
    (safe:GhSafe (M:=M) R U A e)
    (hits:∀i,M.mem i δ→GhMeets (M:=M) R G U e i):
    LCDecodedFunction C w R δ F U e h:=by
  refine ⟨hf,fun i j=>⟨?_,fun h=>function_row_safe C real ff (fun _ _ h=>h) (fun _ _ h=>h) test safe h⟩⟩
  intro ij
  have id' := hf.input_mem_of_pairMember ij
  obtain ⟨r,rr,er,ri⟩:=hits i id'
  obtain ⟨_,_,x,xr,y,yr,spl,xi⟩:=(gc.2 r i).mp ri
  obtain ⟨_,x',_,y',_,spl',i',_,j',jd,xi',yj',ij'⟩:=(test r).mp (safe r rr er)
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl spl'
  obtain rfl:=ff.2 x i i' xi xi'
  obtain rfl:=hf.1.2 i j j' ij ij'
  exact ⟨id',jd,r,rr,er,x,xr,y,yr,spl,xi,yj'⟩

include C in
theorem function_code_decoded_exact {w R κ δ F F' U U' e h h' A:M.Domain}
    (real:Baire_d I w R)
    (ff:M.IsSetFunction I F)
    (hf:M.IsSetFunctionFromTo I h κ κ)
    (fs:∀x i,Rd_entry_d x i F'→Rd_entry_d x i F)
    (us:∀e r,Rd_entry_d e r U'→Rd_entry_d e r U)
    (test:LCFunctionTest C w R κ F h A)
    (safe:GhSafe (M:=M) R U A e)
    (dec:LCDecodedFunction C w R δ F' U' e h'):
    M.IsRestrictionOf I h' h δ:=by
  have sub i j (ij:Rd_entry_d i j h'):Rd_entry_d i j h:=
    function_row_safe C real ff fs us test safe ((dec.2 i j).mp ij)
  refine ⟨dec.1.1.1,fun i j=>⟨fun h'ij=>⟨dec.1.input_mem_of_pairMember h'ij,sub i j h'ij⟩,?_⟩⟩
  rintro ⟨id',ij⟩
  obtain ⟨j',_,ij'⟩:=dec.1.2.2 i id'
  exact (hf.1.2 i j j' ij (sub i j' ij')).symm ▸ ij'

#print axioms function_test_exists
#print axioms function_test_hit
#print axioms function_row_safe
#print axioms function_code_original_decode
#print axioms function_code_decoded_exact
end UltimateL.RouteCol.LCFD
