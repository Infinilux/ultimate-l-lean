import UltimateL_WoodinGHClubWords

/-! Pair two existing indices by reading the two coordinate reals. All
index comparisons then use only bounded quantifiers. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {R U V D E P G H f g : M.Domain}

set_predicate GhClubPairCode / ghClubPairCode_m (w f g X Y E G p n) in M :=
  ⟪∃ x ∈ X, ∃ y ∈ Y, kpair0_sat_l(p,x,y) ∧ ∃ i ∈ w, ∃ j ∈ w,
    rd_entry0_sat_l(x,i,E) ∧ rd_entry0_sat_l(y,j,G) ∧
    rd_entry0_sat_l(n,i,f) ∧ rd_entry0_sat_l(n,j,g)⟫

theorem gh_club_pair_delta {n} (w f g X Y E G p a : Term n) :
    (ghClubPairCode_m w f g X Y E G p a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))

variable (hw : M.IsOmega w) (idx : Kc_index_d J w f g)
    (ex : Gs_index_d w X E) (gy : Gs_index_d w Y G)
    {p q i j : M.Domain}

include hw idx ex gy in
theorem gh_club_pair_exists (prod : M.IsCartesianProduct J P X Y) (pp : M.mem p P) :
    ∃ n, M.mem n w ∧ GhClubPairCode w f g X Y E G p n := by
  obtain ⟨x,xx,y,yy,pair⟩ := (prod p).mp pp
  obtain ⟨u,uw,xu⟩ := ex.1.2.1 x xx
  obtain ⟨v,vw,yv⟩ := gy.1.2.1 y yy
  obtain ⟨n,code⟩ := oc_pair_exists_l J Z ((hw.isOrdinal K).mem uw) ((hw.isOrdinal K).mem vw)
  exact ⟨n,oc_pair_natural_l J Z hw uw vw code,x,xx,y,yy,pair,u,uw,v,vw,xu,yv,
    (idx.read n u v).mpr ⟨uw,vw,code⟩⟩

include idx ex gy in
theorem gh_club_pair_uniq (hi : GhClubPairCode w f g X Y E G p i)
    (hj : GhClubPairCode w f g X Y E G p j) : i = j := by
  obtain ⟨x,xx,y,yy,pair,u,uw,v,vw,xu,yv,read⟩ := hi
  obtain ⟨s,_,t,_,pair',a,aw,b,bw,sa,tb,read'⟩ := hj
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  obtain rfl := ex.1.2.2 x xx u uw a aw xu sa
  obtain rfl := gy.1.2.2 y yy v vw b bw yv tb
  exact oc_pair_unique_l J Z ((idx.read i _ _).mp read).2.2 ((idx.read j _ _).mp read').2.2

include idx ex gy in
theorem gh_club_pair_inj (iw : M.mem i w) (hp : GhClubPairCode w f g X Y E G p i)
    (hq : GhClubPairCode w f g X Y E G q i) : p = q := by
  obtain ⟨x,xx,y,yy,pair,u,uw,v,vw,xu,yv,iu,iv⟩ := hp
  obtain ⟨s,sx,t,ty,pair',a,aw,b,bw,sa,tb,ia,ib⟩ := hq
  obtain rfl := idx.fst.2.2 i iw u uw a aw iu ia
  obtain rfl := idx.snd.2.2 i iw v vw b bw iv ib
  obtain rfl := ex.2 x xx s sx _ uw xu sa
  obtain rfl := gy.2 y yy t ty _ vw yv tb
  exact kpair_unique_l M Z.1 pair pair'

#print axioms gh_club_pair_delta
#print axioms gh_club_pair_exists
#print axioms gh_club_pair_uniq
#print axioms gh_club_pair_inj
end UltimateL.Intro.RankMarker
