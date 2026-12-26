import UltimateL_WoodinGHOmissionClosure
import UltimateL_WoodinGHLevelPreimage

/-! Diagonalizing over one common program table produces a real set
outside all first-exit unions. A second diagonal takes care of signs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

variable {T V C : M.Domain}
    (br : M.MemberSubset B R) (seed : Seed (M:=M) A R S)
    (tr : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (miss : ¬ GhPresented Z w R θ B) (bt : M.mem B T)

include real ad dc th finite mn ok small bad br seed tr st ready miss bt in
set_option maxHeartbeats 1800000 in
theorem gh_exit_diagonal_in_ready :
    ∃ D, M.MemberSubset D R ∧ M.mem D T ∧ ¬ GhLevelUnion Z w R θ κ D := by
  obtain ⟨f,g,U,V,idx,rt,ut,vt,rows⟩ :=
    gh_exit_universal_rows Z real ad dc th finite mn ok small bad br seed tr st ready miss bt
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr st ready
  have ft := tr R rt f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gt := tr R rt g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rt
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ ghReadyRead_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) .newest .newest
    delta0 := deltaₛ ghReadyRead_delta .. }
  let ρ : Env M 6 := ⟨fun i => [w,R,f,g,U,V].get i,fun _ => w⟩
  obtain ⟨P,pt,law⟩ := plain_jensen_limit_separation Z lim seed.transitive lev rt φ ρ
    (Fin.cases wt (Fin.cases rt (Fin.cases ft (Fin.cases gt
      (Fin.cases ut (Fin.cases vt (fun i => i.elim0)))))))
  obtain ⟨D,dt,cm⟩ := (plain_jensen_limit_rud Z lim lev).exists_l K .diff rt pt rt
  refine ⟨D,fun y h => ((cm y).mp h).1,dt,?_⟩
  rintro ⟨W,parts,union⟩
  obtain ⟨s,sr,row⟩ := rows W D parts union
  have read : M.mem s P ↔ GhReadyRead w R f g U V s s := by
    rw [law,and_iff_right sr]
    simp only [schema_read,φ,ghReadyRead_sat_l Z.1]
    rfl
  exact iff_not_self ((read.trans ((row s).trans (and_iff_right sr)).symm).trans
    ((cm s).trans (and_iff_right sr)))

include real ad dc th finite in
theorem gh_exit_union_below_nonlevel
    (dr : M.MemberSubset D R) (outside : ¬ GhLevelUnion Z w R θ κ D)
    (lev : GhLevelUnion Z w R θ κ H) : EitherReduces (M:=M) w R H D := by
  have hr : M.MemberSubset H R := by
    obtain ⟨_,_,law⟩ := lev
    exact fun y h => ((law y).mp h).1
  apply Classical.byContradiction
  intro no
  have lt := gh_wadge_strict_of_not_reverse Z real finite
    (unary_wadge_semilinearity_of_ad Z real ad) dr hr
    (fun r => no ((gh_signed_iff_either_reduces Z real finite hr).mp r))
  obtain ⟨h,map,law⟩ := lt.1
  have cont := (gh_continuous_iff_prefix_map Z real finite).mpr map
  apply outside
  apply gh_level_preimage Z real ad dc th finite lev cont
  intro y
  constructor
  · intro yd
    obtain ⟨z,zr,yz⟩ := cont.1.2.2 y (dr y yd)
    exact ⟨dr y yd,z,yz,(law y (dr y yd) z zr yz).mp yd⟩
  rintro ⟨yr,z,yz,zh⟩
  exact (law y yr z (cont.1.output_mem_of_pairMember yz) yz).mpr zh

include real ad dc th finite mn ok small bad br seed tr st ready miss bt in
theorem gh_exit_strict_bound_in_ready :
    ∃ C, M.MemberSubset C R ∧ M.mem C T ∧
      ∀ H, GhLevelUnion Z w R θ κ H → WadgeStrict w R H C := by
  obtain ⟨D,dr,dt,out⟩ :=
    gh_exit_diagonal_in_ready Z real ad dc th finite mn ok small bad br seed tr st ready miss bt
  obtain ⟨C,cr,ct,lt⟩ := gh_ready_internal_strict_jump Z real ad finite dr seed tr st ready dt
  refine ⟨C,cr,ct,fun H lev => ?_⟩
  have hd := gh_exit_union_below_nonlevel Z real ad dc th finite dr out lev
  obtain ⟨_,_,law⟩ := lev
  have hr : M.MemberSubset H R := fun y h => ((law y).mp h).1
  apply gh_wadge_strict_of_not_reverse Z real finite (unary_wadge_semilinearity_of_ad Z real ad) hr cr
  intro red
  have cd := either_reduces_trans Z real ((gh_signed_iff_either_reduces Z real finite cr).mp red) hd
  exact gh_not_reverse_of_wadge_strict Z real finite cr lt
    ((gh_signed_iff_either_reduces Z real finite cr).mpr cd)

#print axioms gh_exit_diagonal_in_ready
#print axioms gh_exit_union_below_nonlevel
#print axioms gh_exit_strict_bound_in_ready
end UltimateL.Intro.RankMarker
