import UltimateL_Woodin44CjDichotomy
import UltimateL_Woodin44NativeQReturn

/-! Apply the fixed-equivalence dichotomy to the positive-tree
profile names for the same original N,x,f,g,E.  The fixed Q and its
agreement with the actual profile names are item ②-2, not proved here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded LargeCardinal Pmax FilterZF
open UltimateL.Woodin44.SectionProfiles
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- Usual ordinary-formula ∞-Borel reading. A single fixed formula
with ordinal packet P is evaluated on P and each input u in L[P,u].
No game, scale, or witness-reflection condition is part of this definition. -/
def GhCjInfinityBorel (R A : M.Domain) : Prop :=
  ∃ τ P, M.IsOrdinal τ ∧ M.MemberSubset P τ ∧ ∃ φ : Formula 1 2, φ.FreeClosed ∧
    ∀ u, M.mem u R → (GhCjRelativeTruth Z φ P u ↔ M.mem u A)

include Z
theorem gh_cj_native_graph_packet {w R : M.Domain} (real : Baire_d J w R) (Q : M.Domain)
    (code : ∀ A, M.MemberSubset A R → GhCjInfinityBorel Z R A) :
    ∃ P, (∀ i, M.mem i P → M.IsOrdinal i) ∧ ∃ φ : Formula 1 2, φ.FreeClosed ∧
      GhCjRepresents Z w R P Q φ := by
  obtainₛ A,memA := ⟪u ∈ R | ∃ a ∈ R, ∃ b ∈ R, GhSplit(w,u,a,b) ∧ rd_entry0_sat_l(a,b,Q)⟫ using J
  obtain ⟨τ,P,ot,sub,φ,cl,rd⟩ := code A (fun a h => ((memA a).mp h).1)
  refine ⟨P,fun i ip => ot.mem (sub i ip),φ,cl,?_⟩
  intro u a b ur ar br s
  refine (rd _ ur).trans ⟨?_,?_⟩
  · intro ua
    obtain ⟨_,x,_,y,_,s',xy⟩ := (memA u).mp ua
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s' s
    exact xy
  · intro q
    exact (memA u).mpr ⟨ur,a,ar,b,br,s,q⟩

theorem gh_cj_ADplus_fixed_equivalence {w R Q : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (eqv : Qt_equiv_d R Q)
    (code : ∀ A, M.MemberSubset A R → GhCjInfinityBorel Z R A) :
    GhProfileQuotientDichotomy Z R Q := by
  obtain ⟨P,po,φ,cl,rep⟩ := gh_cj_native_graph_packet Z real Q code
  exact gh_cj_fixed_Q_dichotomy Z real ad dc po eqv cl rep

theorem gh_cj_item23_original_trees
    {A R S θ w o κ U F T T₀ B γ j Y V P Rows Tbl L Col : M.Domain}
    (seed : Seed (M:=M) A R S) (theta : ThetaAt Z seed θ)
    (real : Baire_d J w R) (ow : M.mem o w)
    (ok : M.IsOrdinal κ) (pair : M.IsCartesianProduct J U w κ) (space : Fseq_space_d J w U F)
    (core : GhActualLeftCore Z w U F T R B T₀) (tr : Tree_d F T₀)
    (old : ∀ x, Fn0_d w w x → (Tp_projection_d J w w U F T₀ x ↔ M.mem x B))
    (go : M.IsOrdinal γ) (word : M.IsSetInjectionFromTo J j F γ)
    (neg : Cm_d R B Y) (pf : M.IsSetFunctionFromTo J P Y V)
    (ht : ∀ y G, Rd_entry_d y G P → SectionHeight Z w U T₀ y G)
    (tbl : M.IsSetFunctionFromTo J Tbl T₀ Rows)
    (row : ∀ p r, Rd_entry_d p r Tbl → ProfileRow Z Y P p r)
    (col : M.IsSetFunctionFromTo J Col T₀ L)
    (colRead : ∀ p s, M.mem p T₀ → RealPrefix Z w U p s → Rd_entry_d p s Col)
    (Q : (relativeModel Z S).Domain) (eqQ : Qt_equiv_d (seed.real Z) Q)
    (fit : ∀ Names, (∀ a v, Rd_entry_d a v Names ↔ M.mem a R ∧
        ∃ h, GhActualNamedNode Z w U F T R B T₀ o a h ∧ GhProfileNodeKey Col Tbl h v) →
      ∀ a b, M.mem a R → M.mem b R → (Rd_entry_d a b Q.val ↔ GhMatchesNamedKey (M:=M) Names a b))
    (noWO : ∀ O, ¬ M.IsSetCodedWellOrder J O R)
    (ad : AD_d J) {v x f g E : (relativeModel Z S).Domain}
    (low : Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) v (seed.real Z))
    (adN : AD_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))))
    (dcN : Dc_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) v)
    (ib : ∀ B, (relativeModel Z S).MemberSubset B (seed.real Z) →
      GhCjInfinityBorel (la_model_zf_l S Z seed.transitive) (seed.real Z) B)
    (er : (relativeModel Z S).MemberSubset E (seed.real Z))
    (original : GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z))
    (self : FlipReduces (M:=relativeModel Z S) v (seed.real Z) E E)
    (high : EitherReduces (M:=M) w R E.val B) (br : M.MemberSubset B R) :
    ∃ C p : (relativeModel Z S).Domain, M.mem p.val θ ∧ Cm_d (seed.real Z) E C ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p E ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p C ∧
      GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z) := by
  have dich := gh_cj_ADplus_fixed_equivalence (la_model_zf_l S Z seed.transitive) low adN dcN eqQ ib
  exact gh_profile_fixed_Q_one_sign_scs Z seed theta real ow ok pair space core tr old go word
    neg pf ht tbl row col colRead Q eqQ fit dich noWO ad low er original self high br

#print axioms gh_cj_ADplus_fixed_equivalence
#print axioms gh_cj_item23_original_trees
end UltimateL.Intro.RankMarker
