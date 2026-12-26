import UltimateL_WoodinSteelSharpTraceCritical
import UltimateL_WoodinGHScottLeast
/-! A genuine, nontrivial, outer-definable elementary self-embedding of the
entire marked L(C,R), constructed from the high outer measure. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (ι : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀

private theorem same_range_iso {P : Structure.{0}} (v : FullMap P M)
    (same : ∀ a, (∃ p,v.map p=a) ↔ ∃ x,ι.map x=a) :
    ∃ k : FullMap P N, Function.Surjective k.map ∧ ∀ p,ι.map (k.map p)=v.map p := by
  have get p := (same (v.map p)).mp ⟨p,rfl⟩
  let k (p : P.Domain) : N.Domain := Classical.choose (get p)
  have eq p : ι.map (k p)=v.map p := Classical.choose_spec (get p)
  have inj : Function.Injective k := fun {x y} h => v.inj ((eq x).symm.trans ((congrArg ι.map h).trans (eq y)))
  let map : FullMap P N := ⟨k,inj,by
    intro p x
    rw [← ι.mem,eq]
    constructor
    · intro h
      obtain ⟨q,qp,eq'⟩ := (v.full p _).mp h
      exact ⟨q,qp,ι.inj ((eq q).trans eq')⟩
    · rintro ⟨q,qp,rfl⟩
      exact (eq q).symm ▸ v.mem.mpr qp⟩
  refine ⟨map,fun x => ?_,eq⟩
  obtain ⟨p,h⟩ := (same (ι.map x)).mpr ⟨x,rfl⟩
  exact ⟨p,ι.inj ((eq p).trans h)⟩

set_option maxHeartbeats 2400000 in
theorem measured_marked_critical_embedding {w R C S θ κ : N.Domain} {U : M.Domain}
    (real : Baire_d J w R) (cr : N.MemberSubset C R) (seed : Seed (M:=N) C R S)
    (whole : ∀ x, La_d (M:=N) S x) (rangeS : ∀ y, La_d (M:=M) (ι.map S) y ↔ ∃ x,ι.map x=y)
    (th : Theta J R θ) (ok : N.IsOrdinal κ) (ad : AD_d J)
    (minimum : ∀ Q, N.IsPowerSetOf Q R → InternalWadgeMinimal w R Q) (tk : N.mem θ κ)
    (wk : N.mem w κ) (dc : Dc_d I (ι.map w))
    (ultra : Maximal_d (ℳ:=M) (ι.map κ) U) (np : Ed_nonprincipal_d (M:=M) U)
    (cc : Ed_complete_d (M:=M) (ι.map κ) (ι.map κ) U) :
    ∃ j : N.Domain → N.Domain, Function.Injective j ∧
      (∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ ρ : Env N n,
        Formula.satisfies (image_env_l j ρ) φ ↔ Formula.satisfies ρ φ) ∧
      (∀ x, N.mem x S ∨ x=S → j x=x) ∧ j C=C ∧ j R=R ∧ (∀ r, N.mem r R → j r=r) ∧
      (∀ i, N.mem i κ → j i=i) ∧ N.mem κ (j κ) ∧
      (∃ a, N.mem a (j κ) ∧ ∀ i, N.mem i κ → j i≠a) ∧
      ∀ x y, TraceShift (M:=M) (ι.map S) (ι.map κ) U (ι.map x) (ι.map y) ↔ j x=y := by
  let u := trace_filter W Z ι ultra
  let P := nu_pred_structure_l J u W
  obtain ⟨zp,j₀,im,inj,elem,_,miss⟩ := whole_marked_trace_embedding W Z ι real cr seed whole th ok ad minimum tk ultra np cc
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet W R
  have semi := unary_wadge_semilinearity_of_ad W real ad
  obtain ⟨α,G,rw⟩ := ranked_wadge_of_internal_minima W real semi pow (minimum Q pow)
  obtain rfl := gh_union_ranked_theta W real th rw semi
  have rows := trace_real_rows W Z ι real th ok rw tk ultra cc
  have ch : TraceChoice W κ (fun a => M.mem (ι.map a) U) := trace_almost_choice W real cr seed whole rows
  obtain ⟨v,vals⟩ := trace_collapse W Z ι rangeS ultra zp.1 (image_omega_kp_l ι.map ι.inj ι.full W K real.1)
    (ι.mem.mpr wk) dc cc
  have rangeP := collapse_range_exact W Z ι rangeS ultra ch v vals rows real cr seed whole
  obtain ⟨k,onto,ke⟩ := same_range_iso ι v (fun a => (rangeP a).symm.trans (rangeS a))
  let j (x : N.Domain) := k.map (j₀ x)
  have fix x (xs : N.mem x S ∨ x=S) : j x=x := ι.inj ((ke _).trans
    (collapse_fixes_seed_point W Z ι rangeS ultra ch v vals rows real cr seed xs (im x)))
  have low (i : N.Domain) (ik : N.mem i κ) : j i=i := ι.inj ((ke _).trans
    (collapse_fixes_short_ordinal W Z ι ultra rangeS ch v vals ok cc ik (im i)))
  have sub (i : N.Domain) (ik : N.mem i κ) : N.mem i (j κ) := low i ik ▸
    k.mem.mpr ((nu_pred_image_member_l J u (im i) (im κ)).mpr ik)
  have moved : N.mem κ (j κ) := by
    have oj' : M.IsOrdinal (ι.map (j κ)) := by
      change M.IsOrdinal (ι.map (k.map (j₀ κ)))
      rw [ke]
      exact shifted_ordinal W Z ι ultra ch v ok (im κ)
    have oj : N.IsOrdinal (j κ) := (KP.kp_ord_image_l K₀ K ι.map ι.inj ι.full).mpr oj'
    rcases ok.trichotomy W.1 oj (KP.difference_exists_d K₀) (KP.intersection_exists_d K₀ _ _) with same|lt|gt
    · obtain ⟨a,ak,notconst⟩ := miss
      have ia : N.mem (k.map a) κ := (same _).mpr (k.mem.mpr ak)
      exact (notconst _ ia (k.inj (low _ ia))).elim
    · exact lt
    · exact (KP.mem_irrefl_d K₀ _ (sub _ gt)).elim
  obtain ⟨p,hp,tc⟩ := seed
  have cs := tc.1 p tc.2.1 C ((hp C).mpr (.inl rfl))
  have rs := tc.1 p tc.2.1 R ((hp R).mpr (.inr rfl))
  refine ⟨j,k.inj.comp inj,?_,fix,fix C (.inl cs),fix R (.inl rs),fun r rr => fix r (.inl (tc.1 R rs r rr)),low,moved,?_,?_⟩
  · intro n φ closed ρ
    let τ : Env P n := image_env_l j₀ ρ
    exact (gh_onto_truth k onto φ τ).symm.trans (elem φ closed ρ τ (fun _ => rfl))
  · obtain ⟨a,ak,h⟩ := miss
    exact ⟨k.map a,k.mem.mpr ak,fun i ik eq => h i ik (k.inj eq)⟩
  · intro x y
    rw [shift_reads W Z ι rangeS ultra ch v vals]
    constructor
    · rintro ⟨p,ix,h⟩
      obtain rfl := (nu_pred_image_eq_l J u ix (im x)).mpr rfl
      exact ι.inj ((ke _).trans h)
    · intro eq
      exact ⟨j₀ x,im x,(ke _).symm.trans (congrArg ι.map eq)⟩

set_option maxHeartbeats 2400000 in
theorem measured_marked_self_embedding {w R C S θ κ : N.Domain} {U : M.Domain}
    (real : Baire_d J w R) (cr : N.MemberSubset C R) (seed : Seed (M:=N) C R S)
    (whole : ∀ x, La_d (M:=N) S x) (rangeS : ∀ y, La_d (M:=M) (ι.map S) y ↔ ∃ x,ι.map x=y)
    (th : Theta J R θ) (ok : N.IsOrdinal κ) (ad : AD_d J)
    (minimum : ∀ Q, N.IsPowerSetOf Q R → InternalWadgeMinimal w R Q) (tk : N.mem θ κ)
    (wk : N.mem w κ) (dc : Dc_d I (ι.map w))
    (ultra : Maximal_d (ℳ:=M) (ι.map κ) U) (np : Ed_nonprincipal_d (M:=M) U)
    (cc : Ed_complete_d (M:=M) (ι.map κ) (ι.map κ) U) :
    ∃ j : N.Domain → N.Domain, Function.Injective j ∧
      (∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ ρ : Env N n,
        Formula.satisfies (image_env_l j ρ) φ ↔ Formula.satisfies ρ φ) ∧
      (∀ x, N.mem x S ∨ x=S → j x=x) ∧ j C=C ∧ j R=R ∧ (∀ r, N.mem r R → j r=r) ∧
      (∃ a, N.mem a (j κ) ∧ ∀ i, N.mem i κ → j i≠a) ∧
      ∀ x y, TraceShift (M:=M) (ι.map S) (ι.map κ) U (ι.map x) (ι.map y) ↔ j x=y := by
  obtain ⟨j,inj,elem,fs,fc,fr,pts,_crit,_moved,extra,graph⟩ :=
    measured_marked_critical_embedding W Z ι real cr seed whole rangeS th ok ad minimum tk wk dc ultra np cc
  exact ⟨j,inj,elem,fs,fc,fr,pts,extra,graph⟩

#print axioms measured_marked_critical_embedding
#print axioms measured_marked_self_embedding
end UltimateL.Intro.RankMarker.SteelCaseTwo
