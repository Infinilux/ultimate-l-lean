import UltimateL_WoodinGHPackDecode

/-! Full assignment support for every successor of an infinite ordinal.
One lower level works for all the sequences in the larger carrier. -/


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

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D L P W V β f g y u l m d : M.Domain}

variable {o h k c a' r' v' i' j' : M.Domain}

include real wk reg seed ju in
set_option maxHeartbeats 3100000 in
theorem gh_pack_above (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (uy : M.MemberSubset U Y)
    (rank : Vr_d Y α X) (suc : M.SuccessorOf α β) (wb : M.mem w β)
    (space : GhRelativeAssignments Z Y w X E) (xu : M.mem X U) : M.mem E U := by
  have tr := seed.transitive
  have xy := uy X xu
  have tx := rank.transitive_l ty xy
  have hw := real.1
  obtain ⟨V,vx,rv,read⟩ := gh_pack_previous Z ty ry xy rank suc
  have sub y (yx : M.mem y X) := (read y (ty X xy y yx)).mp yx
  have wx := tx V vx w (rv.ordinal_subset_l Z ty (ty X xy V vx) w wb)
  obtain ⟨b,L,lb,lev,lu,wl,xl⟩ := gh_pack_level Z real wk reg seed ju xu
  have tl := ja_transitive_l S P₀ tr lev.2
  have ly := uy L lu
  have wu := ja_ordinal_subset_l P₀ tr ju.1 ju.2 w wk
  obtain ⟨P,pl,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lb lev) wl xl
  have rs : M.mem R S := by
    obtain ⟨p,pair,_,ps,_⟩ := seed
    exact tr p ps R ((pair R).mpr (.inr rfl))
  have rl := tl S (gh_club_seed_inside Z lb lev) R rs
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z hw
  have fl := tl R rl f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gl := tl R rl g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨d,s,dw⟩ := hw.1.2 o ow
  have ne : o ≠ d := by
    intro e
    subst d
    exact KP.mem_irrefl_d K o s.predecessor_mem
  have ol := tl w wl o ow
  have dl := tl w wl d dw
  have tags := gh_pack_tags Z lb tr lev tl wl xl fl gl ol dl ty ry ly tx vx rv wb
  refine gh_pack_bounded_space Z ty ly reg.isLimitOrdinal tr ju wu xu lu space ?_
  intro F fe
  have fy := ty E space.1 F fe
  have ff := (space.2 F fy).mp fe
  obtain ⟨H,hy,code⟩ := gh_pack_store Z tl wl xl fl gl ol dl ty ry ly vx pl prod fy ff
  have hx := (read H hy).mpr fun t th => ((code t).mp th).1
  refine gh_pack_decode Z lb tr lev wl xl fl gl ol dl tx ff ?_ pl prod (tl X xl H hx)
  intro i y v iy vX
  exact gh_pack_value_row Z hw idx (tx w wx) ow dw ne tx ff tags sub code iy vX

include real wk reg seed ju in
theorem gh_pack_all_successors (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (uy : M.MemberSubset U Y) (rank : Vr_d Y α X) (suc : M.SuccessorOf α β)
    (wa : M.mem w α) (space : GhRelativeAssignments Z Y w X E)
    (xu : M.mem X U) : M.mem E U := by
  rcases (suc w).mp wa with wb|same
  · exact gh_pack_above Z real wk reg seed ju ty ry uy rank suc wb space xu
  have eq := Z.1.eq_of_same_members w β same
  subst β
  exact gh_pack_successor Z real wk reg seed ju ty ry uy rank suc (real.1.isLimitOrdinal K)
    (fun _ => id) space xu

#print axioms gh_pack_above
#print axioms gh_pack_all_successors
end UltimateL.Intro.RankMarker
