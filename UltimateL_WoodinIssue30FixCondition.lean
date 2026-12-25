import UltimateL_WoodinIssue30CrossModel
/-!
# Issue 30: the elementary image fixes the chosen pointed condition

The elementary map need not be full. The comparison is performed
on arbitrary old finite words (including internally nonstandard
lengths) and then on the entire subset of words. In particular it
does not use a different condition encoding a similar pointed tree.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {V N : Structure.{0}} (ZV : V.Models ZF) (ZN : N.Models ZF)
  (u : FullMap M N) (v : FullMap V N) {j : M.Domain → V.Domain} (el : Elementary j)
  {w : M.Domain} (same : ∀ i, M.mem i w → u.map i = v.map (j i))

theorem issue30_psi_subset {τ : UnarySchema 3} {θ : UnarySchema 4}
    {L p S x f g ξ D : M.Domain}
    (base : Issue30TreeBase Z w L S)
    (psi : Issue30Psi Z (issue30PointedSchema τ) θ p S x f g ξ D) :
    M.MemberSubset p L := by
  obtain ⟨P,V,_,_,_,ord,hp,_⟩ := psi
  obtain ⟨A,U,other,points,_⟩ := issue30_pointed_order Z τ base.1 base.2.1
  obtain ⟨rfl,rfl⟩ := issue30Order_unique _ Z.1 ord other
  exact ((points p).mp hp).1.1.1

include Z ZV ZN el same
theorem issue30_fix_word_set {L S p : M.Domain}
    (base : Issue30TreeBase Z w L S) (sub : M.MemberSubset p L) :
    u.map p = v.map (j p) := by
  let ρ : Env M 2 := ⟨fun i => [L,p].get i,fun _ => L⟩
  have sub' : V.MemberSubset (j p) (j L) := by
    apply (issue30Sub_sat_l (image_env_l j ρ) (.bound 0) (.bound 1)).mp
    apply (el _ (issue30Sub_m_freeClosed _ _ rfl rfl) ρ).mp
    exact (issue30Sub_sat_l ρ (.bound 0) (.bound 1)).mpr sub
  have target := issue30_tree_base_elementary Z ZV el base
  have eq := (issue30_same_words Z ZN u base.1 base.2.1 ZV v target.1 target.2.1).2
  have keep (t : M.Domain) (tl : M.mem t L) : u.map t = v.map (j t) := by
    obtain ⟨n,nw,ft⟩ := (base.2.1 t).mp tl
    have nw' := (base.1.isOrdinal (ZF.modelsKP Z)).transitive n nw
    exact issue30_common_relation Z ZV ZN u v el base.1 same
      ⟨ft.1.1,fun _ _ edge => ⟨nw' _ (ft.input_mem_of_pairMember edge),ft.output_mem_of_pairMember edge⟩⟩
  apply ZN.1.eq_of_same_members
  intro b
  constructor
  · intro bp
    obtain ⟨t,tp,rfl⟩ := (u.full _ _).mp bp
    rw [keep t (sub _ tp)]
    exact v.mem.mpr ((issue30_elem_mem el t p).mp tp)
  · intro bp
    obtain ⟨t,tp,rfl⟩ := (v.full _ _).mp bp
    have small := v.mem.mpr (sub' _ tp)
    rw [← eq] at small
    obtain ⟨a,al,at'⟩ := (u.full L _).mp small
    obtain rfl := v.inj ((keep a al).symm.trans at')
    rw [← keep a al]
    exact u.mem.mpr ((issue30_elem_mem el a p).mpr tp)

theorem issue30_fix_old_real {D : Structure.{0}} (ZD : D.Models ZF) (d : FullMap D N)
    {a R t : D.Domain} (hw : M.IsOmega w) (real : Baire_d (kp_pair_l (ZF.modelsKP ZD)) a R)
    (tr : D.mem t R) {x : M.Domain} (eq : u.map x = d.map t) :
    d.map t = v.map (j x) := by
  have wa := (image_omega_kp_l u.map u.inj u.full Z (ZF.modelsKP ZN) hw).eq_l ZN.1
    (image_omega_kp_l d.map d.inj d.full ZD (ZF.modelsKP ZN) real.1)
  have fx : Structure.IsSetFunctionFromTo I x w w := by
    apply issue30_function_pull Z ZN u
    rw [eq,wa]
    exact image_function_l d.map d.inj d.full ((real.2 t).mp tr)
  rw [← eq]
  exact issue30_common_relation Z ZV ZN u v el hw same
    ⟨fx.1.1,fun _ _ edge => ⟨fx.input_mem_of_pairMember edge,fx.output_mem_of_pairMember edge⟩⟩

#print axioms issue30_fix_word_set
#print axioms issue30_fix_old_real
end UltimateL.Intro.WeakCollapse
