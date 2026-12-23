import UltimateL_WoodinGHUnaryRootBasis
import UltimateL_WoodinGHSeedCone
import UltimateL_WoodinWadgeOrdinalQuotient
import UltimateL_WoodinDerivedODDefinition
import UltimateL_WoodinPointwiseODScale

/-! Steel §7.3 permits a local tree to be OD in *some* L(B,R), without
allowing B as a definition parameter. In the actual traced situation the
ambient rank of B canonically determines its generated class. The entire
native powerset of the reals, not B, is a genuine ambient-OD replacement
seed for the very same class. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R P α F B C S T i : M.Domain}

include Z in
/-- A tie in the genuine ordinal ranking is enough for both signed
reductions. It need not be a tie in the unsigned Wadge ordering. -/
theorem gh_signed_of_rank_tie (semi : UnaryWadgeSemilinearity w R)
    (rank : RankedWadge (D := M) w R P α F)
    (bi : Rd_entry_d B i F) (ci : Rd_entry_d C i F) : EitherReduces (M:=M) w R B C := by
  have bP := (rank.2.2.1.bound_l bi).1
  have cP := (rank.2.2.1.bound_l ci).1
  have ia := (rank.2.2.1.bound_l bi).2
  by_cases bc : Reduces (M:=M) w R B C
  · exact .inl bc
  have ncb : ¬ Reduces (M:=M) w R C B := fun cb =>
    KP.mem_irrefl_d K i ((rank.2.2.2.2 C cP B bP i ia i ia ci bi).mp ⟨cb,bc⟩)
  obtain ⟨B',cm⟩ := cm_exists_l K R B
  obtain ⟨h,hm,read⟩ := (semi B C B' ((rank.1 B).mp bP) ((rank.1 C).mp cP) cm).resolve_left ncb
  refine .inr ⟨h,hm,fun x xr y yr xy => ?_⟩
  exact (Classical.not_not (a := M.mem x B)).symm.trans
    (not_congr (((cm x).trans (and_iff_right xr)).symm.trans (read x xr y yr xy)))

theorem gh_seed_classes_of_rank_tie (real : Baire_d J w R)
    (semi : UnaryWadgeSemilinearity w R) (rank : RankedWadge (D:=M) w R P α F)
    (bi : Rd_entry_d B i F) (ci : Rd_entry_d C i F)
    (s : Seed (M:=M) B R S) (t : Seed (M:=M) C R T) : ∀ z, La_d S z ↔ La_d T z := by
  obtain ⟨I,fs⟩ := ZF.fseq_space_exists_l J Z real.1 w
  have get {a b : M.Domain} (ai : Rd_entry_d a i F) (bj : Rd_entry_d b i F)
      {T' : M.Domain} (t' : Seed (M:=M) b R T') : La_d T' a :=
    let ar := (rank.1 a).mp (rank.2.2.1.bound_l ai).1
    gh_real_set_in_seed_of_signed Z real fs t' ar
      ((gh_signed_iff_either_reduces Z real fs ar).mpr (gh_signed_of_rank_tie Z semi rank ai bj))
  exact fun _ => ⟨gh_real_seed_monotone_param Z t (get bi ci t) s,
    gh_real_seed_monotone_param Z s (get ci bi s) t⟩

private set_predicate RankPairSeed / rankPairSeed_m (B R S) in M :=
  ⟪∃ p, pair_sat_l(p,B,R) ∧ tc_sat_l(p,S)⟫

private set_predicate RankPower / rankPower_m (w R i H) in M using Z, Z.1, K :=
  ⟪∃ P α F B S, RankedWadge(w,R,P,α,F) ∧ rd_entry0_sat_l(B,i,F) ∧
    RankPairSeed(B,R,S) ∧ ∀ z, z ∈ H ↔ z ⊆ R ∧ la_sat_l(S,z)⟫

include Z in
private theorem same_native_od {S T : M.Domain} (eq : ∀ z, La_d S z ↔ La_d T z)
    (y : (relativeModel Z S).Domain) : Od_d (M:=relativeModel Z S) y ↔
      Od_d (M:=relativeModel Z T) ⟨y.val,(eq y.val).mp y.property⟩ := by
  let L (p : M.Domain → Prop) (ne : Nonempty {z // p z}) : Structure :=
    ⟨{z // p z},ne,fun a b => M.mem a.val b.val⟩
  have cast' {p q : M.Domain → Prop} (np : Nonempty {z // p z}) (nq : Nonempty {z // q z})
      (h : p = q) (z : {t // p t}) (hz : q z.val) :
      Od_d (M:=L p np) z ↔ Od_d (M:=L q nq) ⟨z.val,hz⟩ := by
    subst q
    rfl
  exact cast' (relativeModel Z S).nonempty (relativeModel Z T).nonempty
    (funext fun z => propext (eq z)) y _

set_option maxHeartbeats 1250000 in
/-- The canonical replacement seed is ambient OD, including when no
individual real-set generator of this Wadge rank is ambient OD. -/
theorem gh_canonical_od_seed_at_rank (real : Baire_d J w R)
    (semi : UnaryWadgeSemilinearity w R) (rank : RankedWadge (D:=M) w R P α F)
    (bi : Rd_entry_d B i F) (s : Seed (M:=M) B R S) :
    ∃ H T, Seed (M:=M) H R T ∧ Od_d (M:=M) H ∧ Od_d (M:=M) T ∧
      (∀ z, M.mem z H ↔ M.MemberSubset z R ∧ La_d S z) ∧
      ∀ z, La_d S z ↔ La_d T z := by
  let N := relativeModel Z S
  let W := la_model_zf_l S Z s.transitive
  let j := la_inner_l Z s.transitive
  let e : FullMap N M := ⟨Subtype.val,j.inj,j.full⟩
  obtain ⟨H,pow⟩ := ZF.exists_powerSet W (s.real Z)
  have hp (z : M.Domain) : M.mem z H.val ↔ M.MemberSubset z R ∧ La_d S z := by
    constructor
    · intro hz
      obtain ⟨a,ah,rfl⟩ := (e.full H z).mp hz
      exact ⟨(image_subset_iff_l e.map e.inj e.full).mpr ((pow a).mp ah),a.property⟩
    · rintro ⟨zr,hs⟩
      let a : N.Domain := ⟨z,hs⟩
      exact e.mem.mpr ((pow a).mpr ((image_subset_iff_l e.map e.inj e.full).mp zr))
  have bP := (rank.2.2.1.bound_l bi).1
  have io := rank.2.1.mem (rank.2.2.1.bound_l bi).2
  let φ : UnarySchema 3 := ⟨closedₛ rankPower_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i' => [w,R,i].get i',fun _ => w⟩
  have hod : Od_d (M:=M) H.val := by
    apply gh_od_from_parameters Z real.1 φ ρ
      (Fin.cases (hod_od_l (hod_ordinal_l Z (real.1.isOrdinal K))) (Fin.cases
        (gh_baire_od Z real) (Fin.cases (hod_od_l (hod_ordinal_l Z io)) (fun k => k.elim0))))
    intro Y
    have test : φ.denote ρ Y ↔ RankPower (M:=M) w R i Y := by
      simp only [φ,schema_eval,rankPower_sat_l Z]
      rfl
    refine test.trans ⟨?_,?_⟩
    · rintro ⟨P',α',F',C,T,rank',ci,t,law⟩
      have cp := (rank.1 C).mpr ((rank'.1 C).mp (rank'.2.2.1.bound_l ci).1)
      obtain ⟨v,_,cv⟩ := rank.2.2.1.2.1 C cp
      obtain rfl := ranked_wadge_agrees Z rank' rank C i v ci cv
      have same := gh_seed_classes_of_rank_tie Z real semi rank bi cv s t
      exact Z.1.eq_of_same_members Y H.val fun z =>
        (law z).trans ((and_congr Iff.rfl (same z).symm).trans (hp z).symm)
    · rintro rfl
      exact ⟨P,α,F,B,S,rank,bi,s,hp⟩
  obtain ⟨T,t⟩ := seed_exists Z H.val R
  have tod : Od_d (M:=M) T := by
    let ψ : UnarySchema 2 := ⟨closedₛ rankPairSeed_m (.bound 1) (.bound 2) .newest⟩
    let η : Env M 2 := ⟨fun i' => [H.val,R].get i',fun _ => w⟩
    apply gh_od_from_parameters Z real.1 ψ η
      (Fin.cases hod (Fin.cases (gh_baire_od Z real) (fun k => k.elim0)))
    intro Y
    have test : ψ.denote η Y ↔ Seed (M:=M) H.val R Y := by
      simp only [ψ,schema_eval,rankPairSeed_sat_l Z.1]
      rfl
    exact test.trans ⟨fun tr => tr.unique Z t,fun eq => eq.symm ▸ t⟩
  have bt := la_transitive_l T (ZF.models_kpi_l Z) t.transitive (t.contains_left Z)
    ((hp B).mpr ⟨(rank.1 B).mp bP,s.contains_left Z⟩)
  exact ⟨H.val,T,t,hod,tod,hp,fun _ => ⟨gh_real_seed_monotone_param Z t bt s,
    gh_real_seed_monotone_param Z s H.property t⟩⟩

theorem gh_od_of_native_od_at_rank (real : Baire_d J w R)
    (semi : UnaryWadgeSemilinearity w R) (rank : RankedWadge (D:=M) w R P α F)
    (bi : Rd_entry_d B i F) (s : Seed (M:=M) B R S)
    (y : (relativeModel Z S).Domain) (od : Od_d (M:=relativeModel Z S) y) : Od_d (M:=M) y.val := by
  obtain ⟨_,T,t,_,tod,_,same⟩ := gh_canonical_od_seed_at_rank Z real semi rank bi s
  exact ambient_od_of_native_od_of_od_seed Z t.transitive tod ⟨y.val,(same y.val).mp y.property⟩
    ((same_native_od Z same y).mp od)

set_option maxHeartbeats 1500000 in
theorem gh_traced_native_od_lift : GhTraced fun {L} Z R => ∀ B S, L.MemberSubset B R →
    ∀ _s : Seed (M:=L) B R S, ∀ y : (relativeModel Z S).Domain,
      Od_d (M:=relativeModel Z S) y → Od_d (M:=L) y.val := by
  intro V C cnt pc tr ω R A S hr sub ub t D B T br s y od
  let Z := la_model_zf_l S D t.transitive
  let U := t.real D
  obtain ⟨v,hv⟩ := Wadge.reflect_reals D Z (la_inner_l D t.transitive) (r:=U) hr
  obtain ⟨I,fs⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hv.1 v
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z U
  have semi := unary_wadge_semilinearity_of_ad Z hv (gh_trace_ad V C cnt pc tr hr sub ub t)
  obtain ⟨_,F,rank⟩ := ranked_wadge_of_internal_minima Z hv semi pow
    (gh_wadge_minimal_of_degree_minimum Z hv fs pow
      (gh_minimum_in_of_trace C cnt pc tr hr sub ub t v I hv fs))
  obtain ⟨_,_,bi⟩ := rank.2.2.1.2.1 B ((pow B).mpr br)
  exact gh_od_of_native_od_at_rank Z hv semi rank bi s y od

#print axioms gh_signed_of_rank_tie
#print axioms gh_seed_classes_of_rank_tie
#print axioms gh_canonical_od_seed_at_rank
#print axioms gh_traced_native_od_lift
end UltimateL.Intro.RankMarker
