import UltimateL_WoodinIssue30TowerName

/-!
# Issue 30: identify the name with the actual collapsed real

The isomorphism on ω×ω is derived, not assumed. The collapse π can
be any of the presentations from the point test. Coherence with the
one from ct_reals_l suffices. No assumption of external transitivity.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {w δ W Q T : M.Domain}
  (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ W)
  (carrier : Ct_carrier_d I w W Q)
  (order : ∀ a b, Entry_d M a b T ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d a b)
  {G : M.Domain → Prop} (g : Generic_d M Q T Q G)
local_alias "N" => ft_structure_l Z order g
local_alias "E" => extension_l M Z Q T Q G

variable (k : M.Domain → (E).Domain) (kg : ∀ a, Gval_d M Q T Q G a (k a))
    (π : (N).Domain → (E).Domain)
    (cp : ∀ a, Ct_copy_d C order g k a (π a))

include hw wd rank carrier kg cp

theorem issue30_copy_data :
    Function.Injective k ∧
    (∀ a y, (E).mem y (k a) ↔ ∃ x, M.mem x a ∧ k x = y) ∧
    Function.Injective π ∧
    (∀ a y, (E).mem y (π a) ↔ ∃ x, (N).mem x a ∧ π x = y) ∧
    (∃ u, Ft_image_d Z order g w u ∧ π u = k w) ∧
    (∀ t c, M.mem t w → Ft_image_d Z order g t c → π c = k t) := by
  have O := ct_order_l Z carrier order
  have ZE := preserves_zf_l O Z g
  obtain ⟨b,gb⟩ := g.inhabited
  obtain ⟨j,jc,jf,ji⟩ := check_map_l O Z g gb
  have eq : j = k := funext fun t => (gval_check_map_l O Z g gb j jc t _).mp (kg t)
  subst j
  obtain ⟨p,pi,pf,ph,u,iu,_,wu,fix,_⟩ := ct_reals_l C hw wd rank carrier order g k ji jf kg
  have eq : p = π := funext fun x => Ct_copy_d.unique_l C order g k ZE (ph x) (cp x)
  subst p
  exact ⟨ji,jf,pi,pf,⟨u,iu,wu⟩,fix⟩

set_option maxHeartbeats 1000000 in
theorem issue30_real_evaluation (r : Ft_rep_m I G) {L ν : M.Domain}
    (sq : M.IsCartesianProduct I L w w)
    (name : Issue30Name C Q r.condition L r.support r.graph ν)
    (real : Fn0_d (k w) (k w) (π (ft_class_l Z order g r))) :
    Qval_d M Q T Q G ν (π (ft_class_l Z order g r)) := by
  have O := ct_order_l Z carrier order
  have ZE := preserves_zf_l O Z g
  have ZN := ZFC.models_zf_l (ft_models_zfc_l C hw rank (carrier.refines_l I) order g)
  obtain ⟨ki,kf,pi,pf,_,fix⟩ := issue30_copy_data C hw wd rank carrier order g k kg π cp
  have sq' := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) k ki kf sq
  obtain ⟨y,vy⟩ := name_value_l (R:=T) (z:=Q) (U:=G) name.1
  have eq : y = π (ft_class_l Z order g r) := by
    apply issue30_value_eq C order g O k kg kf π pi pf r name _ _ vy
    · intro t ht
      obtain ⟨i,hi,j,hj,pair⟩ := (sq t).mp ht
      obtain ⟨c,ic⟩ := ft_image_total_l Z order g t
      obtain ⟨a,ia⟩ := ft_image_total_l Z order g i
      obtain ⟨b,ib⟩ := ft_image_total_l Z order g j
      let ρ : Env M 3 := ⟨fun u => [t,i,j].get u,fun _ => t⟩
      let η : Env N 3 := ⟨fun u => [c,a,b].get u,fun _ => c⟩
      have img : ∀ i, Ft_image_d Z order g (ρ.bound i) (η.bound i) :=
        Fin.cases ic (Fin.cases ia (Fin.cases ib (fun x => Fin.elim0 x)))
      have pn : KPair_d N c a b :=
        (kpair_sat_l N ZN.1 η .newest (.bound 1) (.bound 2)).mp
          ((ft_project_elementary_l C hw rank (carrier.refines_l I) order g _
            (kpair_m_freeClosed _ _ _ rfl rfl rfl) ρ η img).mpr
            ((kpair_sat_l M Z.1 ρ .newest (.bound 1) (.bound 2)).mpr pair))
      have pe := image_kpair_l π pf pn
      rw [fix i a hi ia,fix j b hj ib] at pe
      exact ⟨c,ic,kpair_unique_l E ZE.1 pe (image_kpair_l k kf pair)⟩
    · intro t ht
      obtain ⟨i,hi,j,hj,pair⟩ := real.1 t ht
      exact (sq' t).mpr ⟨i,hi,j,hj,pair⟩
  exact eq ▸ vy


omit hw wd rank carrier kg cp

def Issue30Exact {n : Nat} (φ : UnarySchema n) (a : Env M n) (w A : M.Domain) : Prop :=
  ∀ x, M.mem x A ↔ Fn0_d w w x ∧ φ.denote a x

noncomputable def issue30Exact_m {n : Nat} (φ : UnarySchema n) : Formula 1 (n+2) :=
  .forallE (.iff (.mem .newest (.bound 2)) (.conj (fn0_m (.bound 1) (.bound 1) .newest)
    (φ.code.erase.bind (Fin.cases .newest (fun i => .bound ⟨i.val+3,by omega⟩)))))

theorem issue30Exact_closed {n : Nat} (φ : UnarySchema n) :
    (issue30Exact_m φ).FreeClosed :=
  ⟨⟨rfl,rfl⟩,fn0_m_freeClosed _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases rfl (fun _ => rfl)) _).mpr
      φ.code.closed⟩

theorem issue30Exact_sat_l (z : M.Models ZF) {n : Nat} (φ : UnarySchema n)
    (a : Env M n) (w A : M.Domain) :
    Formula.satisfies ((a.push A).push w) (issue30Exact_m φ) ↔ Issue30Exact φ a w A := by
  simp only [issue30Exact_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, fn0_sat_l z.1, Formula.satisfies_bind]
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  apply and_congr Iff.rfl
  apply Iff.trans _ (UnarySchema.denote_iff φ a x).symm
  exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun _ => rfl)))

include hw wd rank carrier kg cp in
theorem issue30_image_exact {n : Nat} {φ : UnarySchema n} {a : Env M n}
    {A : M.Domain} (ex : Issue30Exact φ a w A)
    {A' : (N).Domain} (ai : Ft_image_d Z order g A A')
    {η : Env N n} (img : ∀ j, Ft_image_d Z order g (a.bound j) (η.bound j))
    (x : (N).Domain) :
    (N).mem x A' ↔ Fn0_d (k w) (k w) (π x) ∧ φ.denote η x := by
  have ZE := preserves_zf_l (ct_order_l Z carrier order) Z g
  have ZN := ZFC.models_zf_l (ft_models_zfc_l C hw rank (carrier.refines_l I) order g)
  obtain ⟨_,_,pi,pf,⟨w',iw,eq⟩,_⟩ := issue30_copy_data C hw wd rank carrier order g k kg π cp
  have imgs : ∀ j, Ft_image_d Z order g (((a.push A).push w).bound j) (((η.push A').push w').bound j) :=
    Fin.cases iw (Fin.cases ai img)
  have named := (ft_project_elementary_l C hw rank (carrier.refines_l I) order g _
    (issue30Exact_closed φ) ((a.push A).push w) ((η.push A').push w') imgs).mpr
    ((issue30Exact_sat_l Z φ a w A).mpr ex)
  have image := fe_fn_image_l ZN.1 ZE.1 π pi pf w' w' x
  rw [eq] at image
  exact (((issue30Exact_sat_l ZN φ η w' A').mp named) x).trans (and_congr image Iff.rfl)

#print axioms issue30_image_exact
#print axioms issue30_copy_data
#print axioms issue30_real_evaluation
end UltimateL.Intro.WeakCollapse
