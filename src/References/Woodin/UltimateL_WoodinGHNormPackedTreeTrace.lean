import UltimateL_WoodinGHNormPackedTree
import UltimateL_WoodinGHSlidingUnbounded
import UltimateL_WoodinGHNormThetaZeroPayoff

/-! The original code, its exact rank obstruction and the specialization
to one and the same relative model. The scale input is explicit. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000
local_alias "P₀" => ZF.models_kpi_l Z

/- Bounded unpacking as in gh_sliding_hard_presented_length, now
for the original T and its original rank, prior to any presentation. -/
private theorem norm_rank_code_pair_delta {n} (w f g a b c : Term n) :
    (ghCodePair_m w f g a b c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

private theorem norm_rank_unpack_delta {n} (w R f g D p : Term n) :
    (ghNormRankUnpack_m w R f g D p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (norm_rank_code_pair_delta ..))))


theorem gh_norm_hard_packed_outside {w R I x f g E A S U β ζ D Good X C₀ F W T : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (pack : GhNormPackedRank Z w R f g D Good ζ X C₀ F W T) :
    ¬ M.mem T U := by
  intro du
  have lengths := (gh_sliding_hard_lengths Z real idx xr hard).1
  have read c : M.mem c T ↔ M.mem c R ∧ GhNormRankPack (M:=M) w R f g ζ F c := by
    constructor
    · intro ct
      have cr := pack.codeSub c ct
      obtain ⟨u,v,uf,vf,p⟩ := gh_unpair_real Z idx (fn0_of_function_l K ((real.2 c).mp cr))
      have ur := (real.2 u).mpr (fn0_function_l K uf)
      have vr := (real.2 v).mpr (fn0_function_l K vf)
      exact ⟨cr,u,ur,v,vr,p,(pack.compare u v ur vr).mp ((pack.code u v c ur vr p).mp ct)⟩
    · rintro ⟨_,u,ur,v,vr,p,rk⟩
      exact (pack.code u v c ur vr p).mpr ((pack.compare u v ur vr).mpr rk)
  obtain ⟨_,_,_,_,seed,lev,⟨su,ready⟩,_⟩ := hard.1
  have tr := ja_transitive_l S P₀ seed.transitive lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tr su ready
  have rr : M.mem R S := by
    obtain ⟨p,pa,ts,ps,_⟩ := seed
    exact ts p ps R ((pa R).mpr (.inr rfl))
  have ru := tr S su R rr
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have fre u (ur : M.mem u R) := fn0_of_function_l K ((real.2 u).mp ur)
  obtain ⟨B,bu,prod⟩ := gh_club_product Z rud ru ru
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ghNormRankUnpack_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ norm_rank_unpack_delta .. }
  let ρ : Env M 5 := ⟨fun i => [w,R,f,g,T].get i,fun _ => w⟩
  obtain ⟨C,cu,rows⟩ := plain_jensen_limit_separation Z lim seed.transitive lev bu φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases (tr R ru f fr) (Fin.cases (tr R ru g gr)
      (Fin.cases du (fun i => i.elim0))))))
  have entry p : M.mem p C ↔ M.mem p B ∧ GhNormRankUnpack (M:=M) w R f g T p := by
    rw [rows]
    simp only [φ,schema_read,ghNormRankUnpack_sat_l Z.1]
    rfl
  have cmp a b (ar : M.mem a R) (br : M.mem b R) :
      Rd_entry_d a b C ↔ GhRankLt (M:=M) ζ F a b := by
    constructor
    · rintro ⟨p,pa,pc⟩
      obtain ⟨_,u,ur,v,vr,c,cd,pp,code⟩ := (entry p).mp pc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pp pa
      obtain ⟨_,v',vr',z,zr,code',rank⟩ := (read c).mp cd
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (fre u ur) (fre v vr) (fre v' vr') (fre z zr) code code'
      exact rank
    · intro rank
      obtain ⟨c,code⟩ := gh_codePair_exists Z real.1 idx (fre a ar) (fre b br)
      have cr := (real.2 c).mpr (fn0_function_l K code.1)
      have cd := (read c).mpr ⟨cr,a,ar,b,br,code,rank⟩
      obtain ⟨p,pa⟩ := J.total a b
      exact ⟨p,pa,(entry p).mpr ⟨(prod p).mpr ⟨a,ar,b,br,pa⟩,a,ar,b,br,c,cd,pa,code⟩⟩
  exact KP.mem_irrefl_d K ζ (lengths ζ ⟨pack.ordinal,F,C,pack.rank,pack.onto,cu,cmp⟩)

/-- Only the dual-definable fragment, used on the positive side. -/
def GhPackedDeltaScale (w R x f g : M.Domain) : Prop :=
  ∀ T, M.MemberSubset T R → GhDelta21 R x f g T →
    ∃ δ Q G, M.IsOrdinal δ ∧ M.IsCartesianProduct J Q w δ ∧
      GhSemiscale Z w R Q G (fun z => M.mem z T)

theorem gh_packed_delta_scale_of_sigma {w R x f g : M.Domain}
    (scale : GhLocalSigmaScale Z w R x f g) : GhPackedDeltaScale Z w R x f g :=
  fun T tr low => scale T tr low.1

/-- A single internal projection of this very T contradicts hardness.
No scale theorem enters this implication. -/
theorem gh_norm_hard_packed_tree_absurd {w R I x f g E A S U β ζ D Good X C F W T κ : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (pack : GhNormPackedRank Z w R f g D Good ζ X C F W T)
    (ord : M.IsOrdinal κ) (tree : GhOrdinaryProjection Z w κ T) : False :=
  gh_norm_hard_packed_outside Z real idx xr hard pack (hard.2.2.1 T κ pack.codeSub ord tree)

/-- Specialization of gh_norm_fixed_packed_of_trace with the uniform
read law retained, and the positive scale assumption isolated. -/
theorem gh_norm_packed_tree_of_trace {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃h : Nat→V.Domain, Function.Surjective h) (pc : Wd_proper_d (pairs C))
    (trace : V.SatisfiesSentence traceSentence) {ω R₀ B S₀ : V.Domain}
    (full : Baire_d (pairs C) ω R₀) (sub : V.MemberSubset B R₀)
    (ub : UniversalBaire (M:=V) ω R₀ B) (seed : Seed (M:=V) B R₀ S₀) :
    let D := ZFC.models_zf_l C
    let N := relativeModel D S₀
    let Z := la_model_zf_l S₀ D seed.transitive
    let R := seed.real D
    ∀{w I θ x f g E A S U β ζ : N.Domain}, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R →
      Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w f g → Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w I →
      N.mem x R → Theta (kp_pair_l (ZF.modelsKP Z)) R θ → GhNormThetaZero Z R θ →
      GhSlidingHard Z w R I x f g E A S U β ζ →
      ∃ D Good X C₀ F W T, GhNormCanonical Z w R I x f g D ∧
        (∀s, N.mem s Good ↔ ∃Y, GhNormKeep Z w R I x f g D s Y) ∧
        GhNormPackedRank Z w R f g D Good ζ X C₀ F W T ∧ GhDelta21 R x f g T ∧
        ¬ N.mem T U ∧
        (GhPackedDeltaScale Z w R x f g → ∃ κ, N.mem κ θ ∧ GhOrdinaryProjection Z w κ T) := by
  intro D N Z R w I θ x f g E A S U β ζ real idx words xr th zero hard
  have ad := gh_trace_ad V C count pc trace full sub ub seed
  have dc := gh_relative_dc C full sub seed w real.1
  have mn := gh_minimum_in_of_trace C count pc trace full sub ub seed w I real words
  let b : N.Domain := ⟨B,seed.contains_left D⟩
  obtain ⟨s,st⟩ := seed_exists Z b R
  have all : ∀y : N.Domain, La_d s y := by
    have eqs : s.val=S₀ := (st.image D Z (la_inner_l D seed.transitive)).unique D seed
    have eq' : s = (⟨S₀,la_seed_l S₀ (ZF.models_kpi_l D)⟩ : N.Domain) := Subtype.ext eqs
    rw [eq']
    exact la_model_all_l D seed.transitive
  have br : N.MemberSubset b R := fun y hy=>sub y.val hy
  obtain ⟨D',Good,X,C₀,F,W,T,canon,_,labels,pack,low⟩ :=
    gh_norm_hard_packed_delta Z real words dc idx ad xr th zero hard mn br st all
  refine ⟨D',Good,X,C₀,F,W,T,canon,labels,pack,low,gh_norm_hard_packed_outside Z real idx xr hard pack,?_⟩
  intro scale
  obtain ⟨δ,Q,G,ord,pair,sc⟩ := scale T pack.codeSub low
  exact gh_semiscale_to_small_tree Z real th (gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc) ord pair sc

#print axioms gh_norm_hard_packed_outside
#print axioms gh_norm_hard_packed_tree_absurd
#print axioms gh_norm_packed_tree_of_trace
end UltimateL.Intro.RankMarker
