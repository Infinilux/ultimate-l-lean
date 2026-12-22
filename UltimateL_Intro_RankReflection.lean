import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import UltimateL_Intro_PointwiseFailure

/-!
# The rank reflection step for Woodin's pointwise-capture theorem

Existence of a nonempty rank segment satisfying a fixed sentence is
expressed by an actual closed Σ₂ formula. The only use of Ultimate-L is
the existing scheme on standard parameter-free sentences.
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

/-- Witnesses are rank segments of the *given structure*, not assumed
to be externally well-founded or transitive sets in the metatheory. -/
structure RankCut where
  α : M.Domain
  X : M.Domain
  rank : V_d I α X
  ne : Nonempty {x // M.mem x X}

noncomputable abbrev RankCut.model (d : RankCut Z) := rt_model_l d.X d.ne

noncomputable def hasRank (φ : Sentence) : Sentence :=
  Sentence.ofFormula (.existsE (.existsE (.existsE
    (.conj (v_sigma_m (.bound 2) (.bound 1)) (.conj (.mem .newest (.bound 1))
      (lr_rel_m φ.formula (.bound 1) Fin.elim0))))))
    ⟨v_sigma_m_freeClosed _ _ rfl rfl,⟨rfl,rfl⟩,
      lr_rel_closed_l _ φ.freeClosed _ _ rfl (fun i => i.elim0)⟩

theorem hasRank_sigma (φ : Sentence) : Formula.IsSigma2 (hasRank φ).formula :=
  .existsE (.existsE (.existsE (.conj (v_sigma_complexity_l ..)
    (.lift (.lift (.base (.conj (.mem ..) (lr_rel_delta_l ..))))))))

theorem rank_sat {X : M.Domain} (tr : M.TransitiveSet X)
    (ne : Nonempty {x // M.mem x X}) {n} (ρ : Env M n) (t : Term n)
    (eq : t.eval ρ = X) (φ : Sentence) :
    Formula.satisfies ρ (lr_rel_m φ.formula t Fin.elim0) ↔
      (rt_model_l X ne).SatisfiesSentence φ := by
  obtain ⟨x⟩ := (rt_model_l X ne).nonempty
  exact (sc_relative_sat_l tr ne φ.formula φ.freeClosed
    ⟨Fin.elim0,fun _ => x⟩ ρ t Fin.elim0 eq (fun i => i.elim0)).trans (sat_at _ _)

theorem hasRank_iff (φ : Sentence) :
    M.SatisfiesSentence (hasRank φ) ↔ ∃ d : RankCut Z, (d.model Z).SatisfiesSentence φ := by
  obtain ⟨u⟩ := M.nonempty
  let η : Env M 0 := ⟨Fin.elim0,fun _ => u⟩
  rw [← sat_at _ η.free]
  simp only [hasRank, Sentence.ofFormula,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,v_sigma_sat_l (ZF.modelsKP Z)]
  constructor
  · rintro ⟨α,X,t,rank,ht,h⟩
    have ne : Nonempty {x // M.mem x X} := ⟨⟨t,ht⟩⟩
    exact ⟨⟨α,X,rank,ne⟩,(rank_sat (v_transitive_l I (V := X) rank) ne
      (((η.push α).push X).push t) (.bound 1) rfl φ).mp h⟩
  · rintro ⟨d,h⟩
    obtain ⟨t⟩ := d.ne
    exact ⟨d.α,d.X,t.val,d.rank,t.property,(rank_sat (v_transitive_l I d.rank) d.ne
      (((η.push d.α).push d.X).push t.val) (.bound 1) rfl φ).mpr h⟩

theorem rank_reflection (φ : Sentence) (h : M.SatisfiesSentence φ) :
    ∃ d : RankCut Z, (d.model Z).SatisfiesSentence φ := by
  obtain ⟨u⟩ := M.nonempty
  obtain ⟨α,X,rank,_,hx,rf⟩ := ZF.lr_reflect_l I Z φ.formula φ.freeClosed u
  let η : Env M 0 := ⟨Fin.elim0,fun _ => u⟩
  have ne : Nonempty {x // M.mem x X} := ⟨⟨u,hx⟩⟩
  have b := (rf η (fun i => i.elim0)).mp ((sat_at _ η.free).mpr h)
  have e : (fun i : Fin 0 => (.bound i.succ : Term 1)) = Fin.elim0 :=
    funext (fun i => i.elim0)
  rw [e] at b
  exact ⟨⟨α,X,rank,ne⟩,(rank_sat (v_transitive_l I rank) ne (η.push X) .newest rfl φ).mp b⟩

theorem Ultimate.reflect_rank (u : Ultimate Z) {w R Γ : M.Domain}
    (reals : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (φ : Sentence) (h : M.SatisfiesSentence φ) :
    ∃ A, M.mem A Γ ∧ ∃ S, ∃ s : Seed (M := M) A R S,
      let Y := ZFC.models_zf_l (relativeHOD_zfc Z s.transitive)
      ∃ d : RankCut Y, (d.model Y).SatisfiesSentence φ := by
  obtain ⟨A,ha,S,s,truth⟩ := u.reflect reals good (hasRank_sigma φ)
    ((hasRank_iff Z φ).mpr (rank_reflection Z φ h))
  exact ⟨A,ha,S,s,(hasRank_iff _ φ).mp truth⟩

end UltimateL.Intro
