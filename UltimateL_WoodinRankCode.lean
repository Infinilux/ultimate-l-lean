import UltimateL_WoodinDescent

/-! A bounded test for the missing OD witness. Work in ZF, so the
argument applies in each relative Jensen model. The formula is fixed
once and for all. No external standardness of ordinal codes is used.
The reflecting rank need not be below Θ. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def decode : Formula 1 2 :=
  od_eval_m (𝒞 := kpair_convention_l) (.bound 1) .newest

theorem decode_closed : decode.FreeClosed := od_eval_m_freeClosed _ _ rfl rfl

/-- Parameters are q, α. The candidate y and the set X = Vα
are introduced in that order. The evaluation in X is bounded. -/
noncomputable def inRank : UnarySchema 2 :=
  ⟨closedₛ[show Definitional.Formula.FreeClosed
    (Definitional.Formula.existsE (.conj (v_sigma_m (.bound 3) .newest)
      (.conj (.mem (.bound 2) .newest) (.conj (.mem (.bound 1) .newest)
        (lr_rel_m decode .newest (fun i => .bound i.succ.castSucc))))) : Formula 1 3) from
      ⟨v_sigma_m_freeClosed _ _ rfl rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
        lr_rel_closed_l _ decode_closed _ _ rfl (fun _ => rfl)⟩]
    .existsE (.conj (v_sigma_m (.bound 3) .newest)
      (.conj (.mem (.bound 2) .newest) (.conj (.mem (.bound 1) .newest)
        (lr_rel_m decode .newest (fun i => .bound i.succ.castSucc)))) )⟩

def BoundedCode (x : M.Domain) : Prop :=
  ∃ q α X, M.IsOrdinal q ∧ V_d I α X ∧ M.mem q X ∧ M.mem x X ∧
    ∀ y, M.mem y X →
      (Formula.satisfies (((⟨fun _ => q,fun _ => q⟩ : Env M 1).push y).push X)
        (lr_rel_m decode .newest (fun i => .bound i.succ)) ↔ y = x)

theorem od_iff_boundedCode {x : M.Domain} :
    Od_d (M := M) x ↔ BoundedCode Z x := by
  constructor
  · intro od
    obtain ⟨q,hq⟩ := (od_code_range_l I Z).mp od
    obtain ⟨p,hp⟩ := KP.exists_pair (ZF.modelsKP Z) x q
    obtain ⟨α,X,v,_,px,reflect⟩ := ZF.lr_reflect_l I Z decode decode_closed p
    have tx := v_transitive_l I v
    have xX := tx p px x ((hp x).mpr (.inl rfl))
    have qX := tx p px q ((hp q).mpr (.inr rfl))
    refine ⟨q,α,X,od_eval_ordinal_l I Z hq,v,qX,xX,?_⟩
    intro y hy
    let ρ := (⟨fun _ => q,fun _ => q⟩ : Env M 1).push y
    refine (reflect ρ (Fin.cases hy (Fin.cases qX (fun i => i.elim0)))).symm.trans ?_
    exact (od_eval_sat_l I Z.1 ρ (.bound 1) .newest).trans
      ⟨fun h => od_eval_unique_l I Z h hq,fun e => show Od_eval_d I q y from e.symm ▸ hq⟩
  · rintro ⟨q,α,X,oq,v,qX,xX,unique⟩
    let ρ : Env M 2 := ⟨fun i => [q,α].get i,fun _ => q⟩
    refine od_of_unique_l Z inRank ρ
      (Fin.cases oq (Fin.cases (v_ordinal_l I v) (fun i => i.elim0))) ?_
    let ne : Nonempty {b // M.mem b X} := ⟨⟨q,qX⟩⟩
    have view (y) (hy : M.mem y X) :
        Formula.satisfies ((ρ.push y).push X)
          (lr_rel_m decode .newest (fun i => .bound i.succ.castSucc)) ↔ y = x := by
      let η : Env (rt_model_l X ne) 2 :=
        ⟨Fin.cases ⟨y,hy⟩ (fun _ => ⟨q,qX⟩), fun _ => ⟨q,qX⟩⟩
      let σ := (⟨fun _ => q,fun _ => q⟩ : Env M 1).push y
      have read := sc_relative_sat_l (v_transitive_l I v) ne decode decode_closed η
        (σ.push X) .newest (fun i => .bound i.succ) rfl
        (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
      exact (sc_relative_sat_l (v_transitive_l I v) ne decode decode_closed η
        ((ρ.push y).push X) .newest (fun i => .bound i.succ.castSucc) rfl
        (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))).trans
          (read.symm.trans (unique y hy))
    intro y
    simp only [schema_read,inRank,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,v_sigma_sat_l (ZF.modelsKP Z)]
    constructor
    · rintro ⟨Y,hY,_,hy,ev⟩
      obtain rfl := ZF.v_unique_l I Z hY v
      exact (view y hy).mp ev
    · rintro rfl
      exact ⟨X,v,qX,xX,(view _ xX).mpr rfl⟩
#print axioms od_iff_boundedCode
end UltimateL.Intro.RankMarker
