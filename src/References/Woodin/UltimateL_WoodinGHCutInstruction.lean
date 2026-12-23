import UltimateL_WoodinGHCutTruth

/-! Evaluate a single instruction by bounded separation over the actual
assignment set. All parameters come from the original relative Jensen level. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {R E H D n l m r i j o f g s x e c k : M.Domain}

variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C)
    (wc : M.mem w C) (xc : M.mem X C) (rc : M.mem R C) (ec : M.mem E C)
    (space : ∀ f, M.mem f E → M.IsSetFunctionFromTo J f w X)

include hw lim tr lev wc xc rc ec space in
set_option maxHeartbeats 1800000 in
theorem gh_cut_instruction (rw : M.mem r w) (op : Sfm_node_d J w r o)
    (hc : M.mem H C) (dc : M.mem D C) (fn : Fn0_d r D H)
    (rows : ∀ j V, Rd_entry_d j V H → M.MemberSubset V E)
    (read : ∀ f, M.mem f Y ↔ M.mem f E ∧ Snode_d J X R H o f) :
    M.mem Y C := by
  have tag : ∃ q : Fin 4, ∃ i j, Sop_d J q.val o i j := by
    rcases op with ⟨i,j,h,_⟩ | ⟨i,j,h,_⟩ | ⟨i,j,h,_⟩ | ⟨i,j,h,_⟩
    · exact ⟨0,i,j,h⟩
    · exact ⟨1,i,j,h⟩
    · exact ⟨2,i,j,h⟩
    · exact ⟨3,i,j,h⟩
  obtain ⟨q,i,j,inst⟩ := tag
  obtain ⟨iw,jw⟩ := sfm_node_naturals_l J Z hw rw op inst
  have sub := (ja_transitive_l S P₀ tr lev.2) w wc
  let ψ : Delta0UnarySchema 8 := {
    code := closedₛ fv_arg_m q.val (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) .newest (.bound 2) (.bound 1)
    delta0 := deltaₛ fv_arg_delta_l .. }
  let ρ : Env M 8 := ⟨fun l => [j,i,H,D,E,R,X,w].get l,fun _ => X⟩
  have par : ∀ l, M.mem (ρ.bound l) C := Fin.cases (sub j jw) <|
    Fin.cases (sub i iw) <| Fin.cases hc <| Fin.cases dc <| Fin.cases ec <|
      Fin.cases rc <| Fin.cases xc <| Fin.cases wc (fun l => l.elim0)
  obtain ⟨W,wh,cut⟩ := plain_jensen_limit_separation Z lim tr lev ec ψ ρ par
  have eq : W = Y := by
    apply Z.1.eq_of_same_members
    intro f
    rw [cut,read]
    apply and_congr_right
    intro fe
    have test : ψ.toUnarySchema.denote ρ f ↔ Fv_arg_d q.val w X R E D H f i j := by
      simp only [ψ,schema_eval,fv_arg_sat_l Z.1]
      rfl
    exact test.trans ((gh_cut_argument Z (space f fe) iw fn rows q.val).trans
      (snode_decode_l J K q inst).symm)
  exact eq ▸ wh

#print axioms gh_cut_instruction
end UltimateL.Intro.RankMarker
