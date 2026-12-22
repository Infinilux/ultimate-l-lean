import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import UltimateL_Intro_RankReflection

/-!
# Marking a single HOD rank across compactness

The marked set X is the rank segment of the HOD computed **inside**
a UB-generated Jensen model. Its internal rank need not be the rank
segment of the ambient model. All quantifiers below are in the ordinary
language of set theory. Neither truth nor a satisfaction predicate for
the ambient universe is added to the object language.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

namespace RankMarker

noncomputable def isCut : Test :=
  closedₛ[show Definitional.Formula.FreeClosed (Definitional.Formula.existsE (.existsE
    (.conj (v_sigma_m (.bound 1) (.bound 2)) (.mem .newest (.bound 2)))) : Formula 1 1) from
      ⟨v_sigma_m_freeClosed _ _ rfl rfl, rfl,rfl⟩]
    .existsE (.existsE (.conj (v_sigma_m (.bound 1) (.bound 2)) (.mem .newest (.bound 2))))

theorem isCut_iff (ρ : Env M 1) :
    Formula.satisfies ρ isCut.erase ↔ ∃ d : RankCut Z, d.X = ρ.bound 0 := by
  simp only [isCut, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, v_sigma_sat_l (ZF.modelsKP Z)]
  constructor
  · rintro ⟨α,t,lev,ht⟩
    exact ⟨⟨α,ρ.bound 0,lev,⟨⟨t,ht⟩⟩⟩,rfl⟩
  · rintro ⟨d,e⟩
    obtain ⟨x⟩ := d.ne
    exact ⟨d.α,x.val,show V_d I d.α (ρ.bound 0) from e ▸ d.rank,
      show M.mem x.val (ρ.bound 0) from e ▸ x.property⟩

noncomputable def inHOD : Test :=
  closedₛ[show Definitional.Formula.FreeClosed
    (.conj (hod_m (.newest : Term 1)) (rel hodClass isCut.erase .newest (fun _ => .newest))) from
    ⟨hod_m_freeClosed _ rfl,rel_closed _ _ isCut.closed _ _ rfl (fun _ => rfl)⟩]
    .conj (hod_m .newest) (rel hodClass isCut.erase .newest (fun _ => .newest))

theorem inHOD_iff (ρ : Env M 1) :
    Formula.satisfies ρ inHOD.erase ↔
      ∃ d : RankCut (ZFC.models_zf_l (hod_zfc Z)), d.X.val = ρ.bound 0 := by
  let W := ZFC.models_zf_l (hod_zfc Z)
  have read (x : (hod_model_l Z).Domain) (h : x.val = ρ.bound 0) :=
    ((hod_class Z (ρ.bound 0)).rel_sat isCut.erase isCut.closed .newest (fun _ => .newest)
      ρ ⟨fun _ => x,fun _ => x⟩ rfl (fun _ => h.symm)).trans (isCut_iff W _)
  simp only [inHOD,schema_eval,Formula.satisfies_conj_iff,hod_sat_l]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨d,e⟩ := (read ⟨ρ.bound 0,hx⟩ rfl).mp h
    exact ⟨d,congrArg Subtype.val e⟩
  · rintro ⟨d,e⟩
    exact ⟨show Hod_d (M := M) (ρ.bound 0) from e ▸ d.X.property,
      (read d.X e).mpr ⟨d,rfl⟩⟩

noncomputable def marked : Formula 1 1 :=
  .existsE (.conj (reflectSeed_m.bind (fun _ => .newest)) (.conj (la_m .newest (.bound 1))
    (rel jensenClass inHOD.erase .newest (fun _ => .bound 1))))

theorem marked_closed : marked.FreeClosed :=
  ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _ => rfl) _).mpr
      reflectSeed_m_freeClosed, la_m_freeClosed _ _ rfl rfl,
    rel_closed _ _ inHOD.closed _ _ rfl (fun _ => rfl)⟩

/-- The outer set X is the image of a rank cut in a single HOD model. -/
def Mark (X : M.Domain) : Prop :=
  ∃ w R A S, Baire_d I w R ∧ M.MemberSubset A R ∧ UniversalBaire (M := M) w R A ∧
    ∃ s : Seed (M := M) A R S, ∃ d : RankCut (ZFC.models_zf_l (relativeHOD_zfc Z s.transitive)),
      d.X.val.val = X

theorem marked_iff (ρ : Env M 1) :
    Formula.satisfies ρ marked ↔ Mark Z (ρ.bound 0) := by
  have read (S) (hs : M.TransitiveSet S) (x : (relativeModel Z S).Domain)
      (h : x.val = ρ.bound 0) :=
    ((jensen_class Z hs).rel_sat inHOD.erase inHOD.closed .newest (fun _ => .bound 1)
      (ρ.push S) ⟨fun _ => x,fun _ => x⟩ rfl (fun _ => h.symm)).trans
        (inHOD_iff (la_model_zf_l S Z hs) _)
  simp only [marked, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_bind,reflectSeed_sat_l Z,la_sat_l (ZF.modelsKP Z)]
  constructor
  · rintro ⟨S,⟨w,R,A,p,hr,sub,ub,hp,tc⟩,hx,h⟩
    obtain ⟨d,e⟩ := (read S tc.1 ⟨ρ.bound 0,hx⟩ rfl).mp h
    exact ⟨w,R,A,S,hr,sub,ub,⟨p,hp,tc⟩,d,congrArg Subtype.val e⟩
  · rintro ⟨w,R,A,S,hr,sub,ub,s,d,e⟩
    obtain ⟨p,hp,tc⟩ := s
    exact ⟨S,⟨w,R,A,p,hr,sub,ub,hp,tc⟩,show La_d (M := M) S (ρ.bound 0) from e ▸ d.X.val.property,
      (read S tc.1 d.X.val e).mpr ⟨d,rfl⟩⟩

theorem cut_read {e : N.Domain → M.Domain} (inner : Im_d (M := M) (N := N) e)
    (W : N.Models ZF) (d : RankCut W) (φ : Sentence) (ρ : Env M 1)
    (h : e d.X = ρ.bound 0) :
    Formula.satisfies ρ (lr_rel_m φ.formula .newest Fin.elim0) ↔
      (d.model W).SatisfiesSentence φ := by
  let η : Env N 1 := ⟨fun _ => d.X,fun _ => d.X⟩
  have same : ρ.bound = (image_env_l e η).bound :=
    funext (Fin.cases h.symm fun i => i.elim0)
  exact (Formula.closed_env_l _ (lr_rel_closed_l _ φ.freeClosed .newest Fin.elim0
    rfl (fun i => i.elim0)) (ρ := ρ) (η := image_env_l e η) same).trans
      ((delta0_image_l e inner.inj inner.full (lr_rel_delta_l ..) η).symm.trans
        (rank_sat (v_transitive_l _ d.rank) d.ne η .newest rfl φ))

noncomputable def queryBody (φ : Sentence) : Formula 1 1 :=
  .conj marked (.conj (φ.formula.bind Fin.elim0) (lr_rel_m φ.formula .newest Fin.elim0))

theorem query_closed (φ : Sentence) : (queryBody φ).FreeClosed :=
  ⟨marked_closed, (Definitional.Formula.freeClosed_bind_iff_of_closed _
    (fun i => i.elim0) _).mpr φ.freeClosed, lr_rel_closed_l _ φ.freeClosed _ _
      rfl (fun i => i.elim0)⟩

noncomputable def query (φ : Sentence) : Test := closedₛ[query_closed φ] queryBody φ

theorem query_iff (φ : Sentence) (X : M.Domain) :
    Holds (M := M) (query φ) X ↔ Mark Z X ∧ M.SatisfiesSentence φ ∧
      Formula.satisfies (⟨fun _ => X,fun _ => X⟩ : Env M 1)
        (lr_rel_m φ.formula .newest Fin.elim0) := by
  let ρ : Env M 1 := ⟨fun _ => X,fun _ => X⟩
  have h : Formula.satisfies ρ (φ.formula.bind Fin.elim0) ↔ M.SatisfiesSentence φ := by
    rw [Formula.satisfies_bind]
    exact (Formula.closed_env_l φ.formula φ.freeClosed (η := ⟨Fin.elim0,ρ.free⟩)
      (funext (fun i => i.elim0))).trans (sat_at _ _)
  simp only [Holds, query, schema_eval]
  change Formula.satisfies ρ (queryBody φ) ↔ _
  rw [queryBody, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, h, marked_iff Z ρ]

end RankMarker
end UltimateL.Intro
