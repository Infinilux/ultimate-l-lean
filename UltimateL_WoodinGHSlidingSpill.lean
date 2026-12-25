import UltimateL_WoodinGHSlidingClose
import UltimateL_WoodinGHLocalNameStorage
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffModelMinimum

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

set_predicate GhSpillCheck / ghSpillCheck_m (S i C A F W) in M using K, Z.1 :=
  ⟪KP.ord0_sat_l(i) ∧ ja_cert_sat_l(S,A,F,W) ∧ i ∈ A ∧ rd_entry0_sat_l(i,C,F)⟫

include Z in
set_option maxHeartbeats 2400000 in
/-- For the actual hard case all subsets of S are present at Jζ(S).
Only one native Jensen recursion is compressed; there is no assumption of
a chart of Jζ in U, and equality of the powers does not assert that the
power set itself is an element of Jζ. -/
theorem gh_sliding_spill_seed_sets
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (jq : Ja_d S ζ Q) : ∀ B, M.MemberSubset B S → (M.mem B U ↔ M.mem B Q) := by
  have h' := hard
  obtain ⟨⟨_,_,_,_,seed,up,⟨su,ready⟩,_⟩,zb,_⟩ := h'
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr up.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z up tu su ready
  intro B bs
  refine ⟨?_,tu Q (ja_mem_l S P₀ zb jq.2 up.2) B⟩
  intro bu
  obtain ⟨i,ib,C,ic,bc⟩ := (ja_limit_l S P₀ lim up.2 B).mp bu
  obtain ⟨iu,oi⟩ := (ht i).mp ib
  have cu := ja_mem_l S P₀ ib ic up.2
  obtain ⟨W,P,F,wu,pu,fu,cert,ip,entry⟩ :=
    gh_local_native_jensen_certificate Z tu su ready iu oi ⟨oi,ic⟩
  let φ : Formula 1 6 := ghSpillCheck_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have cl : φ.FreeClosed := ghSpillCheck_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  have delta : φ.IsDelta0 :=
    .conj (KP.ord0_delta_l ..) (.conj (ja_cert_delta_l ..) (.conj (.mem ..) (rd_entry0_delta_l ..)))
  obtain ⟨H,T,L,_,_,iso,fixed,small,sh,params,transfer⟩ := gh_sliding_hard_local_reflection
    Z real idx xr hard φ cl delta [B,i,C,P,F,W] (by simp [bu,iu,cu,pu,fu,wu])
  have ss := fixed S sh (fun _ => id)
  have bb := fixed B (params B (by simp)) bs
  have fn := (iso.bijection_l K).1.1
  obtain ⟨i',it,ii⟩ := fn.2.2 i (params i (by simp))
  obtain ⟨C',_,cc⟩ := fn.2.2 C (params C (by simp))
  obtain ⟨P',_,pp⟩ := fn.2.2 P (params P (by simp))
  obtain ⟨F',_,ff⟩ := fn.2.2 F (params F (by simp))
  obtain ⟨W',_,ww⟩ := fn.2.2 W (params W (by simp))
  have read i C P F W :
      Formula.satisfies (ℳ:=M) ⟨fun j => [S,i,C,P,F,W].get j,fun _ => S⟩ φ ↔
        M.IsOrdinal i ∧ Rc_cert_d ja_op_s (ja_env_l S) P F W ∧ M.mem i P ∧ Rd_entry_d i C F :=
    ghSpillCheck_sat_l Z _ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have same := transfer (fun j => [S,i,C,P,F,W].get j) (fun j => [S,i',C',P',F',W'].get j)
    (Fin.cases ss (Fin.cases ii (Fin.cases cc (Fin.cases pp (Fin.cases ff (Fin.cases ww
      (fun j => j.elim0)))))))
  obtain ⟨oi',cert',_,entry'⟩ :=
    (read i' C' P' F' W').mp (same.mp ((read i C P F W).mpr ⟨oi,cert,ip,entry⟩))
  have ic' := (rc_value_sat_l Z.1 ja_op_s (ja_env_l S) i' C').mpr (cert'.value_l entry')
  exact ja_mono_l S P₀ (jq.1.transitive i' (small i' it oi')) ic' jq.2 B
    ((iso.member _ _ _ _ bb cc).mp bc)

include Z in
theorem gh_sliding_spill_real_sets
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (jq : Ja_d S ζ Q) : ∀ B, M.MemberSubset B R → (M.mem B U ↔ M.mem B Q) := by
  have same := gh_sliding_spill_seed_sets Z real idx xr hard jq
  obtain ⟨⟨_,_,_,_,⟨p,pair,tr,ps,_⟩,_⟩,_⟩ := hard
  have rs := tr p ps R ((pair R).mpr (.inr rfl))
  exact fun B br => same B (fun y yb => tr R rs y (br y yb))

#print axioms gh_sliding_spill_seed_sets
#print axioms gh_sliding_spill_real_sets
end UltimateL.Intro.RankMarker
