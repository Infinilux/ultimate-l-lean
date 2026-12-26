import UltimateL_WoodinGHPrincipalExit
import UltimateL_WoodinGHOmegaBlocks

/-! A regular first failure cannot sit above the ordinal Wadge rank
of the first omitted degree if every presented degree is eventually
strictly below the comparison cuts. Least thresholds replace choice. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCutEventually / ghCutEventually_m (w R κ η F P H j i) in M using Z :=
  ⟪∀ o ∈ κ, i ∈ o → ∀ Y ∈ P,
    (∀ p ∈ R, ∀ x ∈ R, ∀ y ∈ R, GhSplit(w,p,x,y) → (p ∈ Y ↔ GhCutLess(η,F,o,x,y))) →
      ∀ k, rd_entry0_sat_l(Y,k,H) → j ∈ k⟫

set_option maxHeartbeats 1600000 in
theorem gh_exit_degree_length {w R θ κ P α H A δ : M.Domain}
    (reg : M.IsRegularCardinal J κ) (norm : GhLocalNorm Z w R θ κ)
    (above : ∀ B, GhPresented Z w R θ B → ∃ i, M.mem i κ ∧ GhLongerCutStrict Z w R B i)
    (cut : ∀ B, M.MemberSubset B R → (GhPresented Z w R θ B ↔ WadgeStrict (D:=M) w R B A))
    (rw : RankedWadge (D:=M) w R P α H) (ha : Rd_entry_d A δ H) :
    M.MemberSubset κ δ := by
  obtain ⟨pow,oa,fn,onto,compare⟩ := rw
  have ko := reg.isCardinal.1
  obtain ⟨ap,da⟩ := fn.bound_l ha
  rcases KP.ordinal_trichotomy_l K ko (oa.mem da) with rfl|kd|dk
  · exact fun _ => id
  · exact (oa.mem da).transitive.memberSubset kd
  exfalso
  obtain ⟨η,F,ord,incl,gf,go,cuts⟩ := norm
  have point j (jd : M.mem j δ) : ∃ i, M.mem i κ ∧ GhCutEventually Z w R κ η F P H j i := by
    have ja := oa.transitive δ da j jd
    obtain ⟨B,bp,bj⟩ := onto j ja
    have pres := (cut B ((pow B).mp bp)).mpr ((compare B bp A ap j ja δ da bj ha).mpr jd)
    obtain ⟨i,ik,larger⟩ := above B pres
    refine ⟨i,ik,fun o ok io Y yp cy k yk => ?_⟩
    exact (compare B bp Y yp j ja k (fn.bound_l yk).2 bj yk).mp
      (larger η F o Y ord gf go (incl o ok) io ((pow Y).mp yp) cy)
  obtainₛ (point) h,hf,read := ⟪j ∈ δ ↦ i ∈ κ | i ∈ κ ∧ GhCutEventually(w,R,κ,η,F,P,H,j,i) ∧
    ∀ v ∈ i, ¬ GhCutEventually(w,R,κ,η,F,P,H,j,v)⟫ using J
  case total =>
    intro j jd
    obtain ⟨i,ik,yes⟩ := point j jd
    obtainₛ D,d := ⟪i ∈ κ | GhCutEventually(w,R,κ,η,F,P,H,j,i)⟫
    obtain ⟨m,md,least⟩ := KP.mem_minimal_exists_d K ⟨i,(d i).mpr ⟨ik,yes⟩⟩
    obtain ⟨mk,test⟩ := (d m).mp md
    exact ⟨m,mk,test,fun v vm bad => least v ((d v).mpr ⟨ko.transitive m mk v vm,bad⟩) vm⟩
  case unique =>
    rintro _ _ i j ⟨ik,x,m⟩ ⟨jk,y,n⟩
    rcases ko.compare_eq_l Z.1 ik jk with eq|ij|ji
    · exact eq
    · exact (n i ij x).elim
    · exact (m j ji y).elim
  obtain ⟨o,ok,bound⟩ := gh_small_assignment_bound Z reg dk
    (ZF.exists_inclusionInjection Z J (fun _ => id)) (fn0_of_function_l K hf)
  obtain ⟨Y,pre,cy⟩ := cuts o ok
  have yr : M.MemberSubset Y R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := pre
    exact fun y h => ((law y).mp h).1
  have yp := (pow Y).mpr yr
  obtain ⟨j,ja,yj⟩ := fn.2.1 Y yp
  have jd := (compare Y yp A ap j ja δ da yj ha).mp ((cut Y yr).mp pre)
  obtain ⟨i,_,ji⟩ := hf.2.2 j jd
  exact KP.mem_irrefl_d K j (((read j i).mp ji).2.2.1 o ok (bound j i ji) Y yp cy j yj)

#print axioms gh_exit_degree_length
end UltimateL.Intro.RankMarker
