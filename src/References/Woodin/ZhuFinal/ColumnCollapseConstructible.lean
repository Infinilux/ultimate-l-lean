import ColumnCollapseFlatRecover
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "K'" => ZF.modelsKP Z

include W Z in
/-- Every true relative constructible set with seed in a full
all-ordinal inner model belongs to that inner model. Exact Jensen
stage recursion is used, not stage comparison by informal ranks. -/
theorem vp_la_full_capture {A B U y : M.Domain} (seed : Seed (M:=M) A B U)
    (ord : ∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {a b : N.Domain} (aA : e.map a=A) (bB : e.map b=B)
    (hy : La_d U y) : ∃z,e.map z=y := by
  let en : Im_d e.map := ⟨e.inj,e.full,fun a ha=>(ord a ha).imp (fun b h=>h.2)⟩
  obtain ⟨s,ss⟩ := seed_exists W a b
  have up := ss.image Z W en
  have se : e.map s=U := (aA ▸ bB ▸ up).unique Z seed
  obtain ⟨α,V,lev,yV⟩ := hy
  obtain ⟨ν,on,eqν⟩ := ord α lev.1
  obtain ⟨X,jX⟩ := ja_value_exists_l s (ZF.models_kpi_l W) ν
  have img := ja_value_image_l e.map e.inj e.full jX
  have eq : e.map X=V := ja_value_unique_l U (ZF.models_kpi_l Z) (se ▸ eqν ▸ img) lev.2
  obtain ⟨z,_,zy⟩ := (e.full X y).mp (eq.symm ▸ yV)
  exact ⟨z,zy⟩

/-- A fixed constructible arithmetic pairing chart, available in
every same-omega relative inner model. -/
theorem vp_constructible_digit_table {w : M.Domain} (hw : M.IsOmega w) :
    ∃o U NP,(∀t,¬M.mem t o)∧Seed (M:=M) o o U∧La_d U NP∧Npair_d (kp_pair_l K') w NP := by
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtain ⟨U,s⟩ := seed_exists Z o o
  let L := relativeModel Z U
  let T := la_model_zf_l U Z s.transitive
  let v : L.Domain := ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) s.transitive (hw.isOrdinal K')⟩
  obtain ⟨NP,digits⟩ := npair_exists_l (kp_pair_l (ZF.modelsKP T)) T (la_omega_l U Z s.transitive hw)
  exact ⟨o,U,NP.val,oe,s,NP.property,kq_digits_image_l T Z Subtype.val (fun _ _ h=>Subtype.ext h)
    (la_inner_l Z s.transitive).full digits⟩

#print axioms vp_la_full_capture
#print axioms vp_constructible_digit_table
end UltimateL.RouteCol

