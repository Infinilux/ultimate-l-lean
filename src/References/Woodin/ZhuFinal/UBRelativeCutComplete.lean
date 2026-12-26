import UBRelativeSecondBound
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

/-- A true full ordinal representative strictly below F modulo U may
leave its local cut outside a large set. Patch only those values by the
common zero. This preserves the entire original degree class. -/
theorem relative_cut_patch {D U F V B X g W z : M.Domain}
    (ultra : IsFilter_d (ℳ:=M) D U)
    (ff : M.IsSetFunctionFromTo J F D B)
    (gf : M.IsSetFunctionFromTo J g D W)
    (cover : ∀ d a v,Rd_entry_d d a F → M.mem v a → M.mem v V)
    (base : ∀ d a,Rd_entry_d d a F → M.mem z a)
    (secs : RelSectionSet D F V X) (lt : RelLt U g F) :
    ∃ h,M.mem h X ∧ RelEq U g h := by
  obtainₛ (point) h,hf,read := ⟪d ∈ D ↦ v ∈ V | ∃ a t,rd_entry0_sat_l(d,a,F) ∧
    rd_entry0_sat_l(d,t,g) ∧ ((t ∈ a ∧ v = t) ∨ (t ∉ a ∧ v=z))⟫ using J
  case value =>
    intro d dd
    obtain ⟨a,_,da⟩ := ff.2.2 d dd
    obtain ⟨t,_,dt⟩ := gf.2.2 d dd
    have unique {v v' : M.Domain} (hv : (M.mem t a ∧ v=t) ∨ (¬ M.mem t a ∧ v=z))
        (hv' : (M.mem t a ∧ v'=t) ∨ (¬ M.mem t a ∧ v'=z)) : v=v' := by
      rcases hv with yes|no <;> rcases hv' with yes'|no'
      · exact yes.2.trans yes'.2.symm
      · exact (no'.1 yes.1).elim
      · exact (no.1 yes'.1).elim
      · exact no.2.trans no'.2.symm
    have choose v (vV : M.mem v V) (hv : (M.mem t a ∧ v=t) ∨ (¬ M.mem t a ∧ v=z)) :
        ∃ v',M.mem v' V ∧ (∃ a t,Rd_entry_d d a F ∧ Rd_entry_d d t g ∧
          ((M.mem t a ∧ v'=t) ∨ (¬ M.mem t a ∧ v'=z))) ∧
          ∀ u,(∃ a t,Rd_entry_d d a F ∧ Rd_entry_d d t g ∧
          ((M.mem t a ∧ u=t) ∨ (¬ M.mem t a ∧ u=z))) → v'=u := by
      refine ⟨v,vV,⟨a,t,da,dt,hv⟩,?_⟩
      rintro u ⟨a',t',da',dt',hu⟩
      have ea : a'=a := ff.1.2 d a' a da' da
      have et : t'=t := gf.1.2 d t' t dt' dt
      subst a'
      subst t'
      exact unique hv hu
    by_cases ta : M.mem t a
    · exact choose t (cover d a t da ta) (.inl ⟨ta,rfl⟩)
    · exact choose z (cover d a z da (base d a da)) (.inr ⟨ta,rfl⟩)
  have hx : M.mem h X := by
    apply (secs h).mpr
    refine ⟨fn0_of_function_l K hf,?_⟩
    intro d a v da dv
    obtain ⟨_,a',t,da',dt,law⟩ := (read d v).mp dv
    have eq : a'=a := ff.1.2 d a' a da' da
    subst a'
    exact law.elim (fun yes => yes.2.symm ▸ yes.1) (fun no => no.2.symm ▸ base d a da)
  refine ⟨h,hx,?_⟩
  obtain ⟨A,au,strict⟩ := lt
  refine ⟨A,au,fun d dd => ?_⟩
  obtain ⟨v,a,dv,da,va⟩ := strict d dd
  obtain ⟨t,_,dt⟩ := hf.2.2 d (ultra.1 A au d dd)
  obtain ⟨_,a',v',da',dv',law⟩ := (read d t).mp dt
  have ea : a'=a := ff.1.2 d a' a da' da
  have ev : v'=v := gf.1.2 d v' v dv' dv
  subst a'
  subst v'
  exact ⟨v,dv,(law.elim (fun h => h.2) (fun no => (no.1 va).elim) : t=v) ▸ dt⟩

theorem section_below_cut {D U F V B X h : M.Domain}
    (ultra : IsFilter_d (ℳ:=M) D U) (ff : M.IsSetFunctionFromTo J F D B)
    (secs : RelSectionSet D F V X) (hx : M.mem h X) : RelLt U h F := by
  have sec := (secs h).mp hx
  have hf := fn0_function_l K sec.1
  refine ⟨D,ultra.2.1,fun d dd => ?_⟩
  obtain ⟨a,_,da⟩ := ff.2.2 d dd
  obtain ⟨v,_,dv⟩ := hf.2.2 d dd
  exact ⟨v,a,dv,da,sec.2 d a v da dv⟩

/-- Exact initial segment of the full ordinal ultraproduct below [F].
Every true total representative below [F] names exactly one actual
bounded quotient class; the representative may be arbitrarily large
off the U-large set. -/
theorem relative_cut_exact_classes {D U F V B X Q g W z : M.Domain}
    (ultra : IsFilter_d (ℳ:=M) D U) (ff : M.IsSetFunctionFromTo J F D B)
    (gf : M.IsSetFunctionFromTo J g D W)
    (cover : ∀ d a v,Rd_entry_d d a F → M.mem v a → M.mem v V)
    (base : ∀ d a,Rd_entry_d d a F → M.mem z a)
    (secs : RelSectionSet D F V X) (quo : RelQuotient U X Q) :
    RelLt U g F ↔ ∃ q,M.mem q Q ∧
      (∃ h,M.mem h q ∧ RelEq U g h) ∧
      ∀ r,M.mem r Q → (∃ h,M.mem h r ∧ RelEq U g h) → r=q := by
  constructor
  · intro lt
    obtain ⟨h,hx,eq⟩ := relative_cut_patch Z ultra ff gf cover base secs lt
    obtain ⟨q,hq⟩ := relative_class_exists Z U X h
    have qq := (quo q).mpr ⟨h,hx,hq⟩
    refine ⟨q,qq,⟨h,class_contains Z ultra secs hx hq,eq⟩,?_⟩
    rintro r rq ⟨k,kr,gk⟩
    obtain ⟨kx,kcl⟩ := class_rebase Z ultra secs quo rq kr
    exact relative_class_mod_eq Z ultra secs kx hx kcl hq
      (relEq_trans Z ultra gf.1 (relEq_symm gk) eq)
  · rintro ⟨q,qq,⟨h,hq,eq⟩,_⟩
    obtain ⟨hx,_⟩ := class_rebase Z ultra secs quo qq hq
    exact relLt_left Z ultra (fn0_function_l K ((secs h).mp hx).1).1
      (relEq_symm eq) (section_below_cut Z ultra ff secs hx)

/-- Order on the initial segment is exactly comparison of arbitrary
full-ordinal representatives in their indicated classes. -/
theorem relative_cut_exact_order {D U F V X Q L g h W W' q r : M.Domain}
    (ultra : IsFilter_d (ℳ:=M) D U) (secs : RelSectionSet D F V X)
    (quo : RelQuotient U X Q)
    (law : ∀ q r,Rd_entry_d q r L ↔ M.mem q Q ∧ M.mem r Q ∧ RelClassLt U q r)
    (qq : M.mem q Q) (rq : M.mem r Q)
    (gf : M.IsSetFunctionFromTo J g D W) (hf : M.IsSetFunctionFromTo J h D W')
    (gq : ∃ k,M.mem k q ∧ RelEq U g k) (hr : ∃ k,M.mem k r ∧ RelEq U h k) :
    RelLt U g h ↔ Rd_entry_d q r L := by
  obtain ⟨u,uq,gu⟩ := gq
  obtain ⟨v,vr,hv⟩ := hr
  obtain ⟨ux,_⟩ := class_rebase Z ultra secs quo qq uq
  obtain ⟨vx,_⟩ := class_rebase Z ultra secs quo rq vr
  have uf := fn0_function_l K ((secs u).mp ux).1
  have vf := fn0_function_l K ((secs v).mp vx).1
  have same : RelLt U g h ↔ RelLt U u v :=
    ⟨fun lt => relLt_right Z ultra hf.1 hv (relLt_left Z ultra gf.1 gu lt),
      fun lt => relLt_right Z ultra vf.1 (relEq_symm hv)
        (relLt_left Z ultra uf.1 (relEq_symm gu) lt)⟩
  exact same.trans ((classLt_read Z ultra secs quo qq rq uq vr).symm.trans
    (((law q r).trans (and_iff_right qq)).trans (and_iff_right rq)).symm)

#print axioms relative_cut_exact_classes
#print axioms relative_cut_exact_order
end UltimateL.HODSeat.RelativeDegree
