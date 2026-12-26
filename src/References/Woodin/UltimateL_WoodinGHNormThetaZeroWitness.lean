import UltimateL_WoodinGHNormThetaZeroPayoff
import UltimateL_WoodinGHNormOrdinalBasis
import UltimateL_WoodinGHConeRead

/-! The omitted ordinal-definable rank payoff gives a genuine OD(real)
definition of the original minimal passing set through its continuous
code. A fixed first-order decoder suffices: neither the original real
set nor a choice of an arbitrary coding basis is a parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhNormContinuousDefinition / ghNormContinuousDefinition_m (p F ζ Y) in M using Z, J, Z.1 :=
  ⟪∃ w R T U V L d a c f g, GhNormArithmeticBasis(w,R,T,U,V,L,d) ∧
    GhSplit(w,p,c,a) ∧ GhSplit(w,a,f,g) ∧
    (∀ z, z ∈ Y ↔ z ∈ R ∧ ∃ v ∈ R, Decodes(w,T,U,V,L,d,c,z,v,v) ∧ GhNormRankPack(w,R,f,g,ζ,F,v))⟫

noncomputable def ghNormODRealRead_m : Formula 1 3 :=
  .existsE (.conj (ob_eval_m (.bound 3) (.bound 2) .newest)
    (.mem (.bound 1) .newest))

theorem gh_norm_od_real_read_closed : ghNormODRealRead_m.FreeClosed :=
  ⟨by apply ob_eval_m_freeClosed <;> rfl,⟨rfl,rfl⟩⟩

include Z in
theorem gh_norm_od_real_read_iff {z p q : M.Domain} :
    Formula.satisfies ⟨fun i => [z,p,q].get i,fun _ => p⟩ ghNormODRealRead_m ↔
      ∃ Y, Ob_eval_d J q p Y ∧ M.mem z Y := by
  simp only [ghNormODRealRead_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,ob_eval_sat_l J Z.1]
  rfl

include Z in
set_option maxHeartbeats 2100000 in
theorem gh_norm_od_real_of_packed_rank {w R f g ζ F E D : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (oz : M.IsOrdinal ζ)
    (od : Od_d F) (er : M.MemberSubset E R)
    (pack : ∀ c, M.mem c D ↔ M.mem c R ∧ GhNormRankPack (M:=M) w R f g ζ F c)
    (red : Reduces (M:=M) w R E D) :
    ∃ p, M.mem p R ∧ Ob_d p E := by
  obtain ⟨⟨v,T,U,V,L,d⟩,hb,arithmetic⟩ := gh_norm_arithmetic_basis Z real
  have same : v = w := hb.reals.1.eq_l Z.1 real.1
  subst v
  obtain ⟨h,map,read⟩ := red
  have cont := (gh_continuous_iff_prefix_map Z hb.reals hb.finite).mpr map
  obtain ⟨c,cr,code⟩ := continuous_baire_graph_real_code Z hb cont
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  obtain ⟨a,ar,inner⟩ := gh_split_pair Z real fr gr
  obtain ⟨p,pr,outer⟩ := gh_split_pair Z real cr ar
  have rule z : M.mem z E ↔ M.mem z R ∧ ∃ y, M.mem y R ∧
      Decodes (M:=M) w T U V L d c z y y ∧ GhNormRankPack (M:=M) w R f g ζ F y := by
    constructor
    · intro ze
      have zr := er z ze
      obtain ⟨y,yr,zy⟩ := cont.1.2.2 z zr
      have yd := (read z zr y yr zy).mp ze
      exact ⟨zr,y,yr,(code z zr y yr y yr).mpr zy,((pack y).mp yd).2⟩
    · rintro ⟨zr,y,yr,cy,yp⟩
      exact (read z zr y yr ((code z zr y yr y yr).mp cy)).mpr ((pack y).mpr ⟨yr,yp⟩)
  let φ : UnarySchema 3 := { code := closedₛ ghNormContinuousDefinition_m (.bound 1) (.bound 2) (.bound 3) .newest }
  let ρ : Env M 3 := ⟨fun i => [p,F,ζ].get i,fun _ => p⟩
  have sat Y : φ.denote ρ Y ↔ GhNormContinuousDefinition Z p F ζ Y := by
    simp only [φ,schema_read,ghNormContinuousDefinition_sat_l Z]
    rfl
  have defn Y : GhNormContinuousDefinition Z p F ζ Y ↔ Y = E := by
    constructor
    · rintro ⟨w',R',T',U',V',L',d',a',c',f',g',arith,outer',inner',rows⟩
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_norm_arithmetic_basis_unique Z arithmetic arith
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 outer outer'
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 inner inner'
      exact Z.1.eq_of_same_members Y E (fun z => (rows z).trans (rule z).symm)
    · rintro rfl
      exact ⟨w,R,T,U,V,L,d,a,c,f,g,arithmetic,outer,inner,rule⟩
  exact ⟨p,pr,ob_closed_l Z p φ ρ
    (Fin.cases (ob_parameter_l Z p) (Fin.cases (ob_of_od_l Z p od)
      (Fin.cases (ob_ordinal_l Z p oz) (fun i => i.elim0))))
    (fun Y => (sat Y).trans (defn Y))⟩

include Z in
theorem gh_norm_hard_fixed_od_real {w R I x f g E A S U β ζ θ : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) :
    ∃ p q, M.mem p R ∧ M.IsOrdinal q ∧
      ∀ z, M.mem z R → (M.mem z E ↔
        Formula.satisfies ⟨fun i => [z,p,q].get i,fun _ => p⟩ ghNormODRealRead_m) := by
  obtain ⟨F,D,od,_,_,packed,_,reduction,_⟩ := gh_norm_hard_od_rank_payoff Z real idx xr th zero hard
  obtain ⟨er,_,_,_,_,_,_,_,_,_,_,_,_,_,P,α,W,rw,ez,_⟩ := hard.1
  have oz := rw.2.1.mem (rw.2.2.1.bound_l ez).2
  obtain ⟨p,pr,defn⟩ := gh_norm_od_real_of_packed_rank Z real idx oz od er packed reduction
  obtain ⟨q,read⟩ := (ob_code_l J Z).mp defn
  have hq := read.elim (fun _ h => od_eval_ordinal_l J Z h.1)
  refine ⟨p,q,pr,hq,?_⟩
  intro z _
  have h : (∃ Y, Ob_eval_d J q p Y ∧ M.mem z Y) ↔ M.mem z E := by
    constructor
    · rintro ⟨Y,ydef,zy⟩
      exact (ob_eval_unique_l J Z ydef read) ▸ zy
    · exact fun ze => ⟨E,read,ze⟩
  exact ((gh_norm_od_real_read_iff Z).trans h).symm

#print axioms gh_norm_od_real_of_packed_rank
#print axioms gh_norm_hard_fixed_od_real
end UltimateL.Intro.RankMarker
