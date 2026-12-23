import UltimateL_WoodinGHLabelLimit

/-! A local limit criterion for separation. Only one nonempty piece of
the canonical set and one prefix are needed. No restriction is placed on
limits through other prefixes, or on the complexity of the labelling. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "D" => ZFC.models_zf_l C
local_alias "J" => pairs C

/-- A labelled subset with one specified nonempty basic neighbourhood.
Only the tree of finite prefixes has to lie in a relative HOD. -/
structure GhLabelledPiece (ω R Γ O P G s : V.Domain) : Prop where
  alphabet : ∃ δ, V.IsOrdinal δ ∧ V.IsCartesianProduct J P ω δ
  prefixes : ∃ F T, Fseq_space_d J ω P F ∧ GhNormTree (M := V) F G T ∧ GhCapturedTree C R Γ T
  inside : ∀ b q, Rd_entry_d b q G → V.mem b O
  unique : ∀ b q t, Rd_entry_d b q G → Rd_entry_d b t G → q = t
  words : ∀ b q, Rd_entry_d b q G → V.IsSetFunctionFromTo J q ω P ∧
    V.IsLeftFunctionProjection J b q ω ω
  through : ∃ b t n, Rd_entry_d b t G ∧ V.mem n ω ∧
    V.IsSetFunctionFromTo J s n P ∧ V.MemberSubset s t

theorem gh_escaping_sequence {ω R Γ O P G s : V.Domain} (real : Baire_d J ω R)
    (miss : ∀ x, V.mem x O ↔ V.mem x R ∧ ¬ RealCapture D R Γ x)
    (piece : GhLabelledPiece C ω R Γ O P G s) :
    ∃ h q x, GhLabelLimit C ω R P G h q x ∧ V.MemberSubset s q ∧
      (∀ n b, Rd_entry_d n b h → V.mem b O) ∧ RealCapture D R Γ x ∧ ¬ V.mem x O := by
  obtain ⟨δ,ord,prod⟩ := piece.alphabet
  obtain ⟨F,T,fs,read,code⟩ := piece.prefixes
  obtain ⟨b,t,n,bt,nw,sf,st⟩ := piece.through
  obtain ⟨h,q,x,cap,sq,limit⟩ := gh_labelled_captured_limit_dense C real ord prod fs
    read code bt nw sf st piece.unique piece.words
  refine ⟨h,q,x,limit,sq,?_,cap,fun hx => ((miss x).mp hx).2 cap⟩
  intro i y iy
  obtain ⟨a,ya⟩ := limit.2.2.2.1 i y iy
  exact piece.inside y a ya

/-- The only domain to which the local limit hypothesis is applied is
the complement of the single fixed UB witness test. -/
def GhLocalLimitBasis : Prop :=
  ∀ (M : Structure.{0}) (c : M.Models ZFC),
    (∃ f : Nat → M.Domain, Function.Surjective f) → Ultimate (ZFC.models_zf_l c) →
    ∀ w R Γ O, Baire_d (pairs c) w R → TopGamma (M := M) w R Γ →
      M.mem O Γ → (∃ x, M.mem x O) →
      (∀ x, M.mem x O ↔ M.mem x R ∧ ¬ GhFixedPass c w R x) →
      ∃ P G s, GhLabelledPiece c w R Γ O P G s ∧
        ∀ h q x, GhLabelLimit c w R P G h q x → M.MemberSubset s q → M.mem x O

theorem gh_no_omission_of_local_limits (basis : GhLocalLimitBasis) : ¬ GhCanonicalOmission := by
  rintro ⟨M,c,cnt,u,w,R,Γ,O,hr,top,ub,ne,read,miss⟩
  obtain ⟨P,G,s,piece,closed⟩ := basis M c cnt u w R Γ O hr top ub ne read
  obtain ⟨h,q,x,limit,sq,_,_,outside⟩ := gh_escaping_sequence c hr miss piece
  exact outside (closed h q x limit sq)

theorem gh_separation_of_local_limits (basis : GhLocalLimitBasis) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_canonical_omission (gh_no_omission_of_local_limits basis)

universe v

theorem gh_strict_of_local_limits (basis : GhLocalLimitBasis)
    {V : Structure.{v}} (C : V.Models ZFC) (u : Ultimate (ZFC.models_zf_l C))
    {w R Γ S : V.Domain} (real : Baire_d (pairs C) w R) (good : TopGamma (M := V) w R Γ)
    (s : Seed (M := V) Γ R S) :
    (∀ A, V.mem A Γ → V.MemberSubset A R ∧ La_d S A) ∧
      ∃ A, V.MemberSubset A R ∧ La_d S A ∧ ¬ V.mem A Γ ∧
        ¬ UniversalBaire (M := V) w R A := by
  let Z := ZFC.models_zf_l C
  refine ⟨fun A h => ⟨((good A).mp h).1,
    la_transitive_l S (ZF.models_kpi_l Z) s.transitive (s.contains_left Z) h⟩,?_⟩
  apply Classical.byContradiction
  intro no
  have fail := FirstOrderSemantics.sound_l (models_ultimateZFC.mpr ⟨C,u⟩)
    (gh_separation_of_local_limits basis)
  apply satisfies_negative.mp fail
  apply (satisfies_trace Z).mpr
  refine ⟨w,R,Γ,real,good,?_⟩
  apply (trace_iff_queries Z real good s).mpr
  refine (all_iff Z real good s (UniversalBaire (M := V) w R)).mpr ?_
  intro A sub la
  exact Classical.byContradiction fun bad =>
    no ⟨A,sub,la,fun h => bad ((good _).mp h).2,bad⟩

#print axioms gh_escaping_sequence
#print axioms gh_no_omission_of_local_limits
#print axioms gh_separation_of_local_limits
#print axioms gh_strict_of_local_limits
end UltimateL.Intro.RankMarker
