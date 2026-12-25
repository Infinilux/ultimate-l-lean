import UltimateL_Woodin44FixedTagNode
import UltimateL_SteelComparison
import UltimateL_WoodinSameRealsSequences

/-! Literal fixedness of the finite tagged construction for the actual
countable tower, not fixedness of the individual old reals as a set. -/
namespace UltimateL.Woodin44.TaggedSource
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem graph_eq {L : Structure.{0}} (W : L.Models ZF) {X Y f g : L.Domain}
    (ff : Fn0_d X Y f) (gf : Fn0_d X Y g)
    (h : ∀ a b, Rd_entry_d a b f → Rd_entry_d a b g) : f=g := by
  let J := kp_pair_l (ZF.modelsKP W)
  have rd a b : Rd_entry_d a b f ↔ Rd_entry_d a b g := by
    refine ⟨h a b,fun ab => ?_⟩
    obtain ⟨v,_,av⟩ := ff.2.1 a (gf.bound_l ab).1
    exact (fn0_function_l (ZF.modelsKP W) gf).1.2 a v b (h a v av) ab ▸ av
  apply W.1.eq_of_same_members
  intro p
  constructor
  · intro pf
    obtain ⟨a,b,kp⟩ := (fn0_function_l (ZF.modelsKP W) ff).1.1 p pf
    obtain ⟨q,kq,qg⟩ := (rd a b).mp ⟨p,kp,pf⟩
    exact kpair_unique_l L W.1 kq kp ▸ qg
  · intro pg
    obtain ⟨a,b,kp⟩ := (fn0_function_l (ZF.modelsKP W) gf).1.1 p pg
    obtain ⟨q,kq,qf⟩ := (rd a b).mpr ⟨p,kp,pg⟩
    exact kpair_unique_l L W.1 kq kp ▸ qf

variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
  (gen : Generic_d M P U P G) (hw : M.IsOmega w) (wd : Woodin_d I δ)
  (rank : V_d I δ V) (car : Ct_carrier_d I w V P) (a : CountablePresentation C order gen)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I car) order gen)
local_alias "D" => extension_l M Z P U P G
local_alias "ZD" => preserves_zf_l (ct_order_l Z car order) Z gen
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map

include hw wd rank car in
theorem tower_real_clock_fixed {c : M.Domain} (clock : Fn0_d w w c) : i (j c)=e c := by
  obtain ⟨wf,nf⟩ := copy_omega C order gen hw wd rank car a
  have el : Elementary j := countable_elementary C order gen hw rank car a
  have cf := lift_fn Z ZN j el clock
  have gf := fn0_of_function_l (ZF.modelsKP ZD)
    (image_function_l e a.e.inj a.e.full (fn0_function_l (ZF.modelsKP Z) clock))
  have gf' := fn0_of_function_l (ZF.modelsKP ZD)
    (image_function_l i a.i.inj a.i.full (fn0_function_l (ZF.modelsKP ZN) cf))
  rw [wf] at gf'
  apply Eq.symm
  apply graph_eq ZD gf gf'
  intro x y xy
  obtain ⟨s,sw,rfl⟩ := (a.e.full w x).mp (gf.bound_l xy).1
  obtain ⟨t,tw,rfl⟩ := (a.e.full w y).mp (gf.bound_l xy).2
  have orig := (image_entry_iff_l e a.e.inj a.e.full (KP.exists_pair (ZF.modelsKP Z)) ZD.1 s t c).mpr xy
  rw [← nf ⟨s,sw⟩,← nf ⟨t,tw⟩]
  exact mapped_edge a.i (lift_edge Z ZN j el orig)

set_predicate TagOmega / tagOmega_m (w) in M := ⟪Formula.satisfies_isOmega_iff(w)⟫
section WordSpaceSyntax
variable (W : M.Models ZF)
local_alias "J₀" => kp_pair_l (ZF.modelsKP W)
set_predicate WordSpace / wordSpace_m (w κ Q F) in M using J₀ :=
  ⟪Formula.satisfies_isCartesianProduct_iff(Q,w,κ) ∧ fseq_space_sat_l(w,Q,F)⟫
end WordSpaceSyntax

include hw wd rank car in
set_option maxRecDepth 1800 in
set_option maxHeartbeats 2000000 in
theorem tower_tagged_source_fixed {κ Q F b z o c H E T : M.Domain}
    (space : WordSpace Z w κ Q F) (bw : M.mem b w) (zw : M.mem z w) (ow : M.mem o w)
    (clock : Fn0_d w w c) (kh : i (j κ)=e κ) (hh : i (j H)=e H) (eh : i (j E)=e E)
    (tag : TaggedTree (M:=M) w κ Q F b z o c H E T) : i (j T)=e T := by
  have el : Elementary j := countable_elementary C order gen hw rank car a
  obtain ⟨wf,nf⟩ := copy_omega C order gen hw wd rank car a
  have cf := tower_real_clock_fixed C order gen hw wd rank car a clock
  have oN : N.IsOmega (j w) := by
    let v : Env M 1 := ⟨fun _ => w,fun _ => w⟩
    exact (tagOmega_sat_l (image_env_l j v) (.bound 0)).mp
      ((el _ (tagOmega_m_freeClosed _ rfl) v).mp
        ((tagOmega_sat_l v (.bound 0)).mpr hw))
  have oD := image_omega_kp_l e a.e.inj a.e.full Z (ZF.modelsKP ZD) hw
  let r : Env M 4 := ⟨fun k => [w,κ,Q,F].get k,fun _ => w⟩
  have sp := (wordSpace_sat_l ZN ZN.1 (image_env_l j r) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((el _ (wordSpace_m_freeClosed _ _ _ _ rfl rfl rfl rfl) r).mp
      ((wordSpace_sat_l Z Z.1 r (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr space))
  change WordSpace ZN (j w) (j κ) (j Q) (j F) at sp
  have p₁ : D.IsCartesianProduct (kp_pair_l (ZF.modelsKP ZD)) (e Q) (e w) (e κ) := image_product_l e a.e.inj a.e.full space.1
  have p₂ : D.IsCartesianProduct (kp_pair_l (ZF.modelsKP ZD)) (i (j Q)) (i (j w)) (i (j κ)) := image_product_l i a.i.inj a.i.full sp.1
  rw [wf,kh] at p₂
  have qh : i (j Q)=e Q := ZD.1.eq_of_same_members _ _ fun l => (p₂ l).trans (p₁ l).symm
  have f₁ := image_fseq_l Z ZD e a.e.inj a.e.full hw oD space.2
  have oI : D.IsOmega (i (j w)) := wf.symm ▸ oD
  have f₂ := image_fseq_l ZN ZD i a.i.inj a.i.full oN oI sp.2
  rw [wf,qh] at f₂
  have fh : i (j F)=e F := ZD.1.eq_of_same_members _ _ fun l => (f₂ l).trans (f₁ l).symm
  let v : Env M 11 := ⟨fun k => [w,κ,Q,F,b,z,o,c,H,E,T].get k,fun _ => w⟩
  have tag' := (taggedTree_sat_l ZN.1 (image_env_l j v) (.bound 0) (.bound 1)
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)).mp
    ((el _ (taggedTree_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) v).mp
      ((taggedTree_sat_l Z.1 v (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
        (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)).mpr tag))
  have t₁ := tagged_tree_full_image Z ZD a.e tag
  have t₂ := tagged_tree_full_image ZN ZD a.i tag'
  change TaggedTree (M:=D) (i (j w)) (i (j κ)) (i (j Q)) (i (j F)) (i (j b))
    (i (j z)) (i (j o)) (i (j c)) (i (j H)) (i (j E)) (i (j T)) at t₂
  rw [wf,kh,qh,fh,nf ⟨b,bw⟩,nf ⟨z,zw⟩,nf ⟨o,ow⟩,cf,hh,eh] at t₂
  exact ZD.1.eq_of_same_members _ _ fun p => (t₂ p).trans (t₁ p).symm

#print axioms tower_real_clock_fixed
#print axioms tower_tagged_source_fixed
end UltimateL.Woodin44.TaggedSource