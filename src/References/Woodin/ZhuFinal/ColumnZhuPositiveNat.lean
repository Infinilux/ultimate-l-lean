import ColumnZhuCutoffRegular
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ κ z:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (card:M.IsInfiniteCardinal J w κ)
    (cover:∀B,M.MemberSubset B R→(∃γ,M.IsOrdinal γ∧GhOrdinaryProjection Z w γ B)→GhOrdinaryProjection Z w κ B)
    {l r d:M.Domain→M.Domain}
    (coord:GhCoordinates (M:=M) w l r)
    (spl:∀x,Fn0_d w w x→GhSplit Z w x (l x) (r x))
    (zw:M.mem z w) (out:∀x,Fn0_d w w x→Rd_entry_d z (d x) x)

include real card coord zw out in
theorem zpc_exists_nat {body:M.Domain→M.Domain→Prop}
    (yes:ZhuSuslinPC Z w R κ (fun x=>body (l x) (d (r x)))):
    ZhuSuslinPC Z w R κ (fun x=>∃i,M.mem i w∧body x i):=by
  apply zpc_congr Z (zpc_ex Z real card coord (body:=fun x y=>body x (d y)) yes)
  intro x _
  constructor
  · rintro ⟨y,yr,get⟩
    have yf:=fn0_of_function_l K ((real.2 y).mp yr)
    exact ⟨_,(yf.bound_l (out y yf)).2,get⟩
  · rintro ⟨i,iw,get⟩
    obtain ⟨y,yf,law⟩:=fn0_constant_l K (A:=w) iw
    have eq:=gh_digit_eq Z out yf ((law z i).mpr ⟨zw,rfl⟩)
    exact ⟨y,(real.2 y).mpr (fn0_function_l K yf),eq.symm ▸ get⟩

include real ad dc th card cover coord spl zw out in
theorem zpc_all_nat {body:M.Domain→M.Domain→Prop}
    (yes:ZhuSuslinPC Z w R κ (fun x=>body (l x) (d (r x)))):
    ZhuSuslinPC Z w R κ (fun x=>∀i,M.mem i w→body x i):=by
  apply zpc_congr Z (zpc_all Z real ad dc th card cover coord spl (body:=fun x y=>body x (d y)) yes)
  intro x _
  constructor
  · intro h i iw
    obtain ⟨y,yf,law⟩:=fn0_constant_l K (A:=w) iw
    have eq:=gh_digit_eq Z out yf ((law z i).mpr ⟨zw,rfl⟩)
    exact eq ▸ h y ((real.2 y).mpr (fn0_function_l K yf))
  · intro h y yr
    have yf:=fn0_of_function_l K ((real.2 y).mp yr)
    exact h _ (yf.bound_l (out y yf)).2

#print axioms zpc_exists_nat
#print axioms zpc_all_nat
end UltimateL.RouteCol
