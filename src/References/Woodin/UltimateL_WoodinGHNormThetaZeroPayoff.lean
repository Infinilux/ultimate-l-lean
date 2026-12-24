import UltimateL_WoodinGHSlidingUnbounded
import UltimateL_WoodinGHUnionWadgeTheta
import YesMetaZFC.SetTheory.InnerModel.OD.Parameters

/-! In the actual hard branch a single ordinal-definable surjection of
length exactly the first missing degree suffices. Its packed strict
comparison cannot belong to the original carrier; the exact minimum
therefore reduces to it with both signs. No prewellorder bound for an
arbitrary pointclass is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

def GhNormThetaZero (R θ : M.Domain) : Prop :=
  ∀ ζ, M.mem ζ θ → (∃ d, M.mem d ζ) →
    ∃ F, Od_d F ∧ M.IsSetFunctionFromTo J F R ζ ∧ M.IsSetSurjectiveOnto J F R ζ

set_predicate GhNormRankPack / ghNormRankPack_m (w R f g ζ F c) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,c) ∧ GhRankLt(ζ,F,a,b)⟫

set_predicate GhNormRankUnpack / ghNormRankUnpack_m (w R f g D p) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ D, kpair0_sat_l(p,a,b) ∧ GhCodePair(w,f,g,a,b,c)⟫

private theorem norm_rank_code_pair_delta {n} (w f g a b c : Term n) :
    (ghCodePair_m w f g a b c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

private theorem norm_rank_unpack_delta {n} (w R f g D p : Term n) :
    (ghNormRankUnpack_m w R f g D p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (norm_rank_code_pair_delta ..))))

include Z in
set_option maxHeartbeats 2100000 in
theorem gh_norm_hard_od_rank_payoff {w R I x f g E A S U β ζ θ : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) :
    ∃ F D, Od_d F ∧ M.IsSetFunctionFromTo J F R ζ ∧ M.IsSetSurjectiveOnto J F R ζ ∧
      (∀ c, M.mem c D ↔ M.mem c R ∧ GhNormRankPack (M:=M) w R f g ζ F c) ∧
      ¬ M.mem D U ∧ Reduces (M:=M) w R E D ∧ FlipReduces (M:=M) w R E D := by
  have lengths := (gh_sliding_hard_lengths Z real idx xr hard).1
  obtain ⟨_,_,_,_,seed,lev,⟨su,ready⟩,_,_,_,_,sharp,_,cf,P,α,W,rw,ez,_⟩ := hard.1
  have za := (rw.2.2.1.bound_l ez).2
  have zt : M.mem ζ θ := by
    rcases KP.ordinal_trichotomy_l K rw.2.1 th.1 with e|lt|gt
    · exact e ▸ za
    · exact th.1.transitive α lt ζ za
    · exact (gh_union_ranked_bound Z real th rw gt).elim
  obtain ⟨_,⟨nz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  obtain ⟨d,dz⟩ := nz.2.1
  obtain ⟨F,od,fn,onto⟩ := zero ζ zt ⟨d,dz⟩
  obtainₛ D,read := ⟪c ∈ R | GhNormRankPack(w,R,f,g,ζ,F,c)⟫
  have dr : M.MemberSubset D R := fun c cd => ((read c).mp cd).1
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
  have out : ¬ M.mem D U := by
    intro du
    obtain ⟨B,bu,prod⟩ := gh_club_product Z rud ru ru
    let φ : Delta0UnarySchema 5 := {
      code := closedₛ ghNormRankUnpack_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
      delta0 := deltaₛ norm_rank_unpack_delta .. }
    let ρ : Env M 5 := ⟨fun i => [w,R,f,g,D].get i,fun _ => w⟩
    obtain ⟨C,cu,rows⟩ := plain_jensen_limit_separation Z lim seed.transitive lev bu φ ρ
      (Fin.cases wu (Fin.cases ru (Fin.cases (tr R ru f fr) (Fin.cases (tr R ru g gr)
        (Fin.cases du (fun i => i.elim0))))))
    have entry p : M.mem p C ↔ M.mem p B ∧ GhNormRankUnpack (M:=M) w R f g D p := by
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
    exact KP.mem_irrefl_d K ζ (lengths ζ ⟨nz.1,F,C,fn,onto,cu,fun a b ar br => cmp a b ar br⟩)
  obtain ⟨pos,neg⟩ := sharp D dr out
  exact ⟨F,D,od,fn,onto,read,out,pos,neg⟩

#print axioms gh_norm_hard_od_rank_payoff
end UltimateL.Intro.RankMarker
