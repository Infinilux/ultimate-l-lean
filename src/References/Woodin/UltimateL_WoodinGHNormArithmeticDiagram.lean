import UltimateL_WoodinGHNormCertificateDiagram
import UltimateL_WoodinGHNormSignedMapCell
import UltimateL_WoodinRemark44CountableBasis
import UltimateL_WoodinRemark44JensenCover

/-! A genuine arithmetic diagram suffices for all signed continuous
pullbacks. This is a helper diagram, not a component of the minimized
Wadge degree of the main certificate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The genuine seven arithmetic values read in the helper chart.
In particular R is the actual full carrier, not a smaller sample. -/
def ghNormArithmeticValues (b : Basis M) (R : M.Domain) : Fin 7 → M.Domain :=
  fun i => [b.w,R,b.T,b.U,b.V,b.E,b.d].get i

structure GhNormArithmeticDiagram (b : Basis M) (w R f g T A G : M.Domain) : Prop where
  basis : b.Valid Z R
  omega : b.w=w
  chart : GhNormCertificateDiagram Z w R f g T A G
  fields : ∃ n : Fin 7 → M.Domain, ∀ i, M.mem (n i) R ∧
    Rd_entry_d (n i) (ghNormArithmeticValues b R i) G

private set_predicate GhNormDigitImage / ghNormDigitImage_m (w C h e r y) in M :=
  ⟪y ∈ C ∧ ∃ k ∈ w, rd_entry0_sat_l(e,k,r) ∧ rd_entry0_sat_l(y,k,h)⟫

private theorem gh_norm_reals_cover_countable {w R C h x : M.Domain}
    (real : Baire_d J w R) (bound : M.IsSetInjectionFromTo J h C w) (xc : M.mem x C) :
    ∃ F, M.IsSetFunctionFromTo J F R C ∧ M.IsSetSurjectiveOnto J F R C := by
  obtain ⟨e,_,ew⟩ := real.1.1.1
  have unique {r y y'} (rr : M.mem r R) (a : GhNormDigitImage (M:=M) w C h e r y)
      (a' : GhNormDigitImage (M:=M) w C h e r y') : y=y' := by
    obtain ⟨_,k,_,ek,yk⟩ := a
    obtain ⟨_,k',_,ek',yk'⟩ := a'
    obtain rfl := ((real.2 r).mp rr).1.2 _ _ _ ek ek'
    exact bound.2 _ _ _ yk yk'
  obtainₛ (point) F,fF,read := ⟪r ∈ R ↦ y ∈ C |
    GhNormDigitImage(w,C,h,e,r,y) ∨ (GhEqual(y,x) ∧ ¬ ∃ z, GhNormDigitImage(w,C,h,e,r,z))⟫ using J
  case value =>
    intro r rr
    by_cases yes : ∃ y, GhNormDigitImage (M:=M) w C h e r y
    · obtain ⟨y,hy⟩ := yes
      exact ⟨y,hy.1,.inl hy,fun _ p => p.elim (unique rr hy) (fun no => (no.2 ⟨y,hy⟩).elim)⟩
    · exact ⟨x,xc,.inr ⟨rfl,yes⟩,fun _ p => p.elim (fun a => (yes ⟨_,a⟩).elim) (fun no => no.1.symm)⟩
  refine ⟨F,fF,fun y yc => ?_⟩
  obtain ⟨k,kw,yk⟩ := bound.1.2.2 y yc
  obtain ⟨r,rF,law⟩ := ZF.exists_constantFunction Z J (source:=w) kw
  have rr := (real.2 r).mpr rF
  exact ⟨r,rr,(read r y).mpr ⟨rr,.inl ⟨yc,k,kw,(law e k).mpr ⟨ew,rfl⟩,yk⟩⟩⟩

/-- An actual transitive, real-surjected carrier of the entire bounded
arithmetic basis, before making any choices of real names. -/
theorem gh_norm_arithmetic_carrier_exists {w R : M.Domain}
    (real : Baire_d J w R) :
    ∃ b T Q, b.Valid Z R ∧ b.w=w ∧ M.TransitiveSet T ∧ M.MemberSubset R T ∧
      M.IsSetFunctionFromTo J Q R T ∧ M.IsSetSurjectiveOnto J Q R T ∧
      ∀ i, M.mem (ghNormArithmeticValues b R i) T := by
  obtain ⟨b,basis,bw,C,ι,CT,cι,wC,TC,UC,VC,EC,dC⟩ := countable_baire_basis_carrier Z real
  obtain ⟨G,GF,GO⟩ := gh_norm_reals_cover_countable Z real cι wC
  obtain ⟨S,seed⟩ := seed_exists Z R R
  obtain ⟨N,NF,NO⟩ := seed_surjected_by_reals Z real (fun _ => id) seed
  have rS : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inl rfl))
  obtainₛ T,union := ⟪C ∪ S⟫
  have tr : M.TransitiveSet T := by
    intro x xt y yx
    exact (union y).mpr (((union x).mp xt).imp (fun xc => CT x xc y yx)
      (fun xs => seed.transitive x xs y yx))
  have rsub : M.MemberSubset R T := fun x xr => (union x).mpr (.inr (seed.transitive R rS x xr))
  obtain ⟨Q,QF,QO⟩ := baire_union_surj Z real union GF GO NF NO
  have all i : M.mem (ghNormArithmeticValues b R i) T :=
    Fin.cases ((union b.w).mpr (.inl wC)) (Fin.cases ((union R).mpr (.inr rS))
      (Fin.cases ((union b.T).mpr (.inl TC)) (Fin.cases ((union b.U).mpr (.inl UC))
        (Fin.cases ((union b.V).mpr (.inl VC)) (Fin.cases ((union b.E).mpr (.inl EC))
          (Fin.cases ((union b.d).mpr (.inl dC)) (fun j => j.elim0))))))) i
  exact ⟨b,T,Q,basis,bw,tr,rsub,QF,QO,all⟩

/-- A single actual bounded arithmetic chart exists in ZF. Its
index codes may be chosen once and shared across different main H. -/
theorem gh_norm_arithmetic_diagram_exists {w R f g : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) :
    ∃ b T A G, GhNormArithmeticDiagram Z b w R f g T A G := by
  obtain ⟨b,T,Q,basis,bw,tr,rsub,QF,QO,all⟩ := gh_norm_arithmetic_carrier_exists Z real
  obtain ⟨A,L,dia⟩ := gh_norm_certificate_diagram Z real idx tr rsub QF QO
  exact ⟨b,T,A,L,basis,bw,dia,fun i => Classical.choose (dia.surj _ (all i)),
    fun i => Classical.choose_spec (dia.surj _ (all i))⟩

/-- The first slot is the actual unsigned continuous-map code. -/
noncomputable def ghNormReadyMap_m : Formula 1 8 :=
  ghReadyMap_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 0)

theorem gh_norm_ready_map_closed : ghNormReadyMap_m.FreeClosed :=
  ghReadyMap_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

/-- The first three slots are output, input and code, followed by
seven actual arithmetic values. -/
noncomputable def ghNormRunMap_m : Formula 1 10 :=
  decodes_m (.bound 3) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
    (.bound 2) (.bound 1) (.bound 0) (.bound 0)

theorem gh_norm_run_map_closed : ghNormRunMap_m.FreeClosed :=
  decodes_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def ghNormReadyMap_t {m} (p q : Fin m) (a : Fin 8 → Fin m) : Rt_form_m m :=
  gh_real_raw_t ghNormReadyMap_m gh_norm_ready_map_closed p q a

noncomputable def ghNormRunMap_t {m} (p q : Fin m) (a : Fin 10 → Fin m) : Rt_form_m m :=
  gh_real_raw_t ghNormRunMap_m gh_norm_run_map_closed p q a

theorem gh_norm_arithmetic_good_map_exact {b : Basis M} {w R f g T A G c : M.Domain}
    (d : GhNormArithmeticDiagram Z b w R f g T A G)
    {m} (p q : Fin m) (a : Fin 8 → Fin m) (v : Fin m → M.Domain) (vf : v p = f) (vg : v q = g)
    (vr : ∀ i, M.mem (v (a i)) R)
    (val : ∀ i : Fin 8, Rd_entry_d (v (a i)) ([c,b.w,R,b.T,b.U,b.V,b.E,b.d].get i) G) :
    Rt_truth_d A R (ghNormReadyMap_t p q a) v ↔ GhGoodMapCode b R c := by
  let η : Env M 8 := ⟨fun i => [c,b.w,R,b.T,b.U,b.V,b.E,b.d].get i, fun _ => c⟩
  exact (d.chart.evaluates ghNormReadyMap_m gh_norm_ready_map_closed (ghReadyMap_delta ..)
    p q a v η vf vg vr val).trans (ghReadyMap_sat_l Z.1 η ..)

theorem gh_norm_arithmetic_read_map_exact {b : Basis M} {w R f g T A G c x y : M.Domain}
    (d : GhNormArithmeticDiagram Z b w R f g T A G)
    {m} (p q : Fin m) (a : Fin 10 → Fin m) (v : Fin m → M.Domain) (vf : v p = f) (vg : v q = g)
    (vr : ∀ i, M.mem (v (a i)) R)
    (val : ∀ i : Fin 10, Rd_entry_d (v (a i)) ([y,x,c,b.w,R,b.T,b.U,b.V,b.E,b.d].get i) G) :
    Rt_truth_d A R (ghNormRunMap_t p q a) v ↔ Read b c x y y := by
  let η : Env M 10 := ⟨fun i => [y,x,c,b.w,R,b.T,b.U,b.V,b.E,b.d].get i, fun _ => c⟩
  exact (d.chart.evaluates ghNormRunMap_m gh_norm_run_map_closed (decodes_delta ..)
    p q a v η vf vg vr val).trans (decodes_sat_l Z.1 η ..)

#print axioms gh_norm_arithmetic_carrier_exists
#print axioms gh_norm_arithmetic_diagram_exists
#print axioms gh_norm_arithmetic_good_map_exact
#print axioms gh_norm_arithmetic_read_map_exact
end UltimateL.Intro.RankMarker
