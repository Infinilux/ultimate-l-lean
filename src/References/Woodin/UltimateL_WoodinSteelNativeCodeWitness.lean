import UltimateL_WoodinSteelWFAdmissible
import UltimateL_WoodinSteelWindowCanonicalIndex

/-! # Native set-witness transport from canonical wellfounded codes

A native model can be illfounded everywhere above the ordinal chosen by
Steel's heightwise comparison. No external choice of a full comparison
map or a recursion table is needed on either side. The ambient in the
proof is the actual wellfounded small-graph universe. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Sealing
universe u
variable {M N : Structure.{u}}

noncomputable def steelAccessibleCode {x : M.Domain} (h : Acc M.mem x) : SG_set.{u} :=
  ground_map_l (steelWFPart h) (steel_wf_part_wellfounded h) ⟨x,h⟩

/-- The actual sets have accessible canonical collapses and agree there. -/
def SteelCodeMatch (x : M.Domain) (y : N.Domain) : Prop :=
  ∃ (hx : Acc M.mem x) (hy : Acc N.mem y), steelAccessibleCode hx = steelAccessibleCode hy

/-- Native hypotheses, without an inaccessible cardinal, KP chart,
preexisting index dictionary, or global wellfoundedness assumption. -/
structure SteelNativeHCCore (M : Structure.{u}) where
  Z : M.Models ZF
  w : M.Domain
  R : M.Domain
  χ : M.Domain
  omega : M.IsOmega w
  baire : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R
  dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) w
  card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) χ
  limit : M.IsLimitOrdinal χ
  above : M.mem w χ
  acc : Acc M.mem χ

private theorem code_congr {x y : M.Domain} (hx : Acc M.mem x) (hy : Acc M.mem y) (eq : x = y) :
    steelAccessibleCode hx = steelAccessibleCode hy := by cases eq; rfl

private theorem SteelNativeHCCore.chart (a : SteelNativeHCCore M) :
    let aw := a.acc.inv a.above
    ∃ s : SteelHCWindow (steelWFPart aw) M sg_structure.{u},
      (∀ x, s.inside.map x = x.val) ∧ (∀ x, s.out.map x = steelAccessibleCode x.property) ∧
      s.w.val = a.w ∧ s.R.val = a.R := by
  dsimp only
  let k := ZF.modelsKP a.Z
  let I := kp_pair_l k
  let aw := a.acc.inv a.above
  let K := steelWFPart aw
  let inc := steelWFInclusion aw
  obtain ⟨H,her⟩ := ZF.h_exists_l I a.Z a.card
  obtain ⟨U,rank⟩ := ZF.v_exists_l I a.Z a.card.1
  have idFull (t y : M.Domain) : M.mem y (id t) ↔ ∃ v, M.mem v t ∧ id v = y :=
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have au : Acc M.mem U := image_rank_acc_l a.Z id idFull a.acc rank
  have ah : Acc M.mem H := .intro H (fun x xin => by
    obtain ⟨T,μ,tc,low,size⟩ := (her x).mp xin
    exact au.inv (ZF.rk_transitive_bound_l I a.Z tc.1 a.card low size rank x tc.2.1))
  have wh := ZF.h_ordinal_l I a.Z a.limit her a.above
  have ar : Acc M.mem a.R := .intro a.R (fun x xR =>
    ah.inv (kq_function_hmem_l a.Z a.omega a.limit a.above her wh wh ((a.baire.2 x).mp xR)))
  obtain ⟨f,g,idx⟩ := kc_index_exists_l a.Z a.omega
  obtain ⟨z,empty,zw⟩ := a.omega.1.1
  let out := canonicalCopy ((steel_wf_part_admissible a.Z a.omega aw |> KPi.models_iff_l.mp).1.1)
    (steel_wf_part_wellfounded aw)
  let chart : SteelHCWindow K M sg_structure.{u} :=
    { inside := inc, out := out, model := a.Z, w := ⟨a.w,aw⟩, zero := ⟨z,aw.inv zw⟩,
      f := ⟨f,ar.inv ((a.baire.2 f).mpr (fn0_function_l k idx.fst))⟩,
      g := ⟨g,ar.inv ((a.baire.2 g).mpr (fn0_function_l k idx.snd))⟩, R := ⟨a.R,ar⟩,
      budget := ⟨H,ah⟩, χ := a.χ, numbers := a.omega, empty := empty, zw := zw,
      index := idx, baire := a.baire, dc := a.dc, lim := a.limit, above := a.above, hereditary := her }
  exact ⟨chart,fun _ => rfl,fun _ => rfl,rfl,rfl⟩

/-- Reflect an actual arbitrary set witness across the two native
models. The displayed saved objects are the *only* comparisons. In
particular B is not assumed accessible, encoded by a real, known on
the left, or pre-aligned. Its accessibility and agreement are proved. -/
theorem steel_native_witness_from_codes (m : SteelNativeHCCore M) (n : SteelNativeHCCore N)
    {S A α : M.Domain} {S' A' β : N.Domain}
    (rs : SteelCodeMatch m.R n.R) (ss : SteelCodeMatch S S') (pp : SteelCodeMatch A A')
    (oo : SteelCodeMatch α β) {k : Nat} (φ : HcTwoFormula k) (xs : Fin k → M.Domain) (ys : Fin k → N.Domain)
    (tuple : ∀ j, SteelCodeMatch (xs j) (ys j)) {T : N.Domain}
    (upper : HcWitnessAt S' n.w n.R A' β T φ ys) :
    ∃ B : M.Domain, SteelCodeMatch B T ∧ HcWitnessAt S m.w m.R A α B φ xs := by
  obtain ⟨a,ai,ao,aw,ar⟩ := m.chart
  obtain ⟨b,bi,bo,bw,br⟩ := n.chart
  obtain ⟨rh,rh',r⟩ := rs
  obtain ⟨s,s',pS⟩ := ss
  obtain ⟨p,p',pA⟩ := pp
  obtain ⟨h,h',o⟩ := oo
  let mk (x : M.Domain) (hx : Acc M.mem x) : (steelWFPart (m.acc.inv m.above)).Domain := ⟨x,hx⟩
  let mk' (y : N.Domain) (hy : Acc N.mem y) : (steelWFPart (n.acc.inv n.above)).Domain := ⟨y,hy⟩
  let X j := mk (xs j) (tuple j).choose
  let Y j := mk' (ys j) (tuple j).choose_spec.choose
  have rr : a.out.map a.R = b.out.map b.R := by
    exact (ao a.R).trans ((code_congr a.R.property rh ar).trans (r.trans ((code_congr b.R.property rh' br).symm.trans (bo b.R).symm)))
  have vec : ∀ j, a.out.map (X j) = b.out.map (Y j) := fun j =>
    (ao (X j)).trans ((tuple j).choose_spec.choose_spec.trans (bo (Y j)).symm)
  obtain ⟨D,ld⟩ := Relative.ja_value_exists_l (mk S s) (steel_wf_part_admissible m.Z m.omega (m.acc.inv m.above)) (mk α h)
  obtain ⟨D',ld'⟩ := Relative.ja_value_exists_l (mk' S' s') (steel_wf_part_admissible n.Z n.omega (n.acc.inv n.above)) (mk' β h')
  have yy : b.inside.map ∘ Y = ys := funext (fun j => bi _)
  have xx : a.inside.map ∘ X = xs := funext (fun j => ai _)
  have high : HcWitnessAt (b.inside.map (mk' S' s')) (b.inside.map b.w) (b.inside.map b.R)
      (b.inside.map (mk' A' p')) (b.inside.map (mk' β h')) T φ (b.inside.map ∘ Y) := by
    rw [yy,bi,bi,bi,bi,bi,bw,br]; exact upper
  let ZV := ZFC.models_zf_l sg_project_zfc.{u}
  obtain ⟨w,z,f,g⟩ := steel_window_coordinates_eq a b ZV
  obtain ⟨B,B',hit,bc,low⟩ := steel_witness_via_two_windows a b ZV SG_set.mem_wf w z f g rr
    ((ao (mk S s)).trans (pS.trans (bo (mk' S' s')).symm))
    ((ao (mk A p)).trans (pA.trans (bo (mk' A' p')).symm))
    ((ao (mk α h)).trans (o.trans (bo (mk' β h')).symm)) ld ld' φ X Y vec high
  rw [bi] at hit
  subst T
  rw [xx,ai,ai,ai,ai,ai,ai,aw,ar] at low
  exact ⟨B.val,⟨B.property,B'.property,(ao B).symm.trans (bc.trans (bo B'))⟩,low⟩

#print axioms steel_native_witness_from_codes
end UltimateL.Intro.WeakCollapse
