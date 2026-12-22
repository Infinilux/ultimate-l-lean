import UltimateL_WoodinRankCode

/-! Uniform rank bound for OD codes, including in L(A,R).
Only finite reflection is used. There is no bound by Θ here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def readCode : Formula 1 2 :=
  od_eval_m (𝒞 := kpair_convention_l) .newest (.bound 1)
theorem readCode_closed : readCode.FreeClosed := od_eval_m_freeClosed _ _ rfl rfl

/-- The ordinal bound is chosen before the element of A. Within
this rank, the same two-variable relation reads all codes correctly. -/
theorem uniform_rank (A : M.Domain) :
    ∃ α X, V_d I α X ∧ M.IsLimitOrdinal α ∧ M.mem A X ∧
      Lr_reflect_d decode X ∧
      ∀ x, M.mem x A → (Od_d (M := M) x ↔
        ∃ q, M.mem q α ∧ Od_eval_d I q x) := by
  let φ : Lr_formula := ⟨1,.existsE readCode,readCode_closed⟩
  let ψ : Lr_formula := ⟨2,readCode,readCode_closed⟩
  let χ : Lr_formula := ⟨2,decode,decode_closed⟩
  obtain ⟨α,X,v,lim,ax,reflect⟩ := ZF.lr_finite_l I Z [φ,ψ,χ] A
  have ex : Lr_reflect_d (M := M) (.existsE readCode) X :=
    reflect φ (List.mem_cons_self ..)
  have ev : Lr_reflect_d (M := M) readCode X :=
    reflect ψ (.tail _ (.head _))
  refine ⟨α,X,v,lim,ax,reflect χ (.tail _ (.tail _ (.head _))),?_⟩
  intro x hx
  have xX := v_transitive_l I v A ax x hx
  let ne : Nonempty {b // M.mem b X} := ⟨⟨x,xX⟩⟩
  let K := rt_model_l X ne
  let b : K.Domain := ⟨x,xX⟩
  let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let η : Env K 1 := ⟨fun _ => b,fun _ => b⟩
  have existsK := (ex ρ (fun _ => xX)).trans
    (sc_relative_sat_l (v_transitive_l I v) ne _ (show (.existsE readCode : Formula 1 1).FreeClosed from
      readCode_closed) η (ρ.push X) .newest (fun i => .bound i.succ) rfl (fun _ => rfl))
  constructor
  · intro od
    obtain ⟨q,hq⟩ := (od_code_range_l I Z).mp od
    have inside := existsK.mp ((Formula.satisfies_exists_iff ..).mpr
      ⟨q,(od_eval_sat_l I Z.1 (ρ.push q) .newest (.bound 1)).mpr hq⟩)
    obtain ⟨p,hp⟩ := (Formula.satisfies_exists_iff ..).mp inside
    have transfer := (ev (ρ.push p.val) (Fin.cases p.property (fun _ => xX))).trans
      (sc_relative_sat_l (v_transitive_l I v) ne readCode readCode_closed (η.push p)
        ((ρ.push p.val).push X) .newest (fun i => .bound i.succ) rfl
        (Fin.cases rfl (fun _ => rfl)))
    have code : Od_eval_d I p.val x :=
      (od_eval_sat_l I Z.1 (ρ.push p.val) .newest (.bound 1)).mp (transfer.mpr hp)
    exact ⟨p.val,ZF.v_ordinal_height_l Z v (od_eval_ordinal_l I Z code) p.property,code⟩
  · rintro ⟨q,_,h⟩
    exact (od_code_range_l I Z).mpr ⟨q,h⟩

#print axioms uniform_rank
end UltimateL.Intro.RankMarker
