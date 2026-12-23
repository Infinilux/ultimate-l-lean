import UltimateL_WoodinGHReadyMapCode
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.Wadge
variable {w R A B S β T F P U C D c d x y : M.Domain}
variable {b : UltimateL.Intro.Wadge.Basis M} (basis : b.Valid Z R)

/- Uniformly list all continuous preimages of B, using B itself for
invalid graph codes. Decisions compare the two rows, not their codes.
No determinacy or surjectivity of the coding function is assumed. -/

set_predicate GhReadyRow / ghReadyRow_m (w R F U V E d B c x) in M :=
  ⟪(GhReadyMap(w,R,F,U,V,E,d,c) ∧ ∃ y ∈ R, Decodes(w,F,U,V,E,d,c,x,y,y) ∧ y ∈ B) ∨
    (¬ GhReadyMap(w,R,F,U,V,E,d,c) ∧ x ∈ B)⟫

theorem ghReadyRow_delta {n} (w R F U V E d B c x : Term n) :
    (ghReadyRow_m w R F U V E d B c x).IsDelta0 :=
  .disj (.conj (ghReadyMap_delta ..) (.existsMem _ (.conj (decodes_delta ..) (.mem _ _))))
    (.conj (.neg (ghReadyMap_delta ..)) (.mem _ _))

set_predicate GhReadyRed / ghReadyRed_m (w R F U V E d H c a) in M :=
  ⟪∃ k ∈ R, GhReadyMap(w,R,F,U,V,E,d,k) ∧
    ∀ x ∈ R, ∀ y ∈ R, Decodes(w,F,U,V,E,d,k,x,y,y) →
      (rd_entry0_sat_l(c,x,H) ↔ rd_entry0_sat_l(a,y,H))⟫

theorem ghReadyRed_delta {n} (w R F U V E d H c a : Term n) :
    (ghReadyRed_m w R F U V E d H c a).IsDelta0 :=
  .existsMem _ <| .conj (ghReadyMap_delta ..) <| .forallMem _ <| .forallMem _ <|
    .imp (decodes_delta ..) (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

def GhReadyRows (b : UltimateL.Intro.Wadge.Basis M) (R B U : M.Domain) :=
  ∀ c x, M.mem c R → M.mem x R →
    (Rd_entry_d c x U ↔ GhReadyRow (M:=M) b.w R b.T b.U b.V b.E b.d B c x)

def GhReadyStrictRows (b : UltimateL.Intro.Wadge.Basis M) (R U C : M.Domain) :=
  ∀ c d, M.mem c R → M.mem d R → (Rd_entry_d c d C ↔
    GhReadyRed (M:=M) b.w R b.T b.U b.V b.E b.d U c d ∧
    ¬ GhReadyRed (M:=M) b.w R b.T b.U b.V b.E b.d U d c)

include basis in
set_option maxHeartbeats 1600000 in
theorem gh_ready_row_rep (rows : GhReadyRows b R B U) (red : WadgeRed (D:=M) b.w R A B) :
    ∃ c, M.mem c R ∧ ∀ x, M.mem x R → (Rd_entry_d c x U ↔ M.mem x A) := by
  obtain ⟨h,map,law⟩ := red
  have cont := (gh_continuous_iff_prefix_map Z basis.reals basis.finite).mpr map
  obtain ⟨c,cr,good,read⟩ := gh_good_map_code Z basis cont
  refine ⟨c,cr,fun x xr => (rows c x cr xr).trans ⟨?_,?_⟩⟩
  · rintro (⟨_,y,yr,rd,yb⟩|⟨bad,_⟩)
    · exact (law x xr y yr ((read x xr y yr).mp rd)).mpr yb
    · exact (bad good).elim
  · intro xa
    obtain ⟨y,yr,xy⟩ := cont.1.2.2 x xr
    exact .inl ⟨good,y,yr,(read x xr y yr).mpr xy,(law x xr y yr xy).mp xa⟩

include basis in
set_option maxHeartbeats 1600000 in
theorem gh_ready_row_bound (rows : GhReadyRows b R B U) (cr : M.mem c R)
    (ca : ∀ x, M.mem x R → (Rd_entry_d c x U ↔ M.mem x A)) :
    WadgeRed (D:=M) b.w R A B := by
  by_cases good : GhGoodMapCode b R c
  · obtain ⟨h,cont,read⟩ := gh_good_map_graph Z good
    refine ⟨h,(gh_continuous_iff_prefix_map Z basis.reals basis.finite).mp cont,?_⟩
    intro x xr y yr xy
    refine (ca x xr).symm.trans ((rows c x cr xr).trans ⟨?_,fun yb =>
      .inl ⟨good,y,yr,(read x xr y yr).mpr xy,yb⟩⟩)
    rintro (⟨_,z,zr,rd,zb⟩|⟨bad,_⟩)
    · exact cont.1.1.2 x z y ((read x xr z zr).mp rd) xy ▸ zb
    · exact (bad good).elim
  · obtain ⟨h,map,eq⟩ := map_id_of_baire Z basis.reals
    refine ⟨h,map,?_⟩
    intro x xr y yr xy
    have e := (eq x xr y yr).mp xy; subst y
    refine (ca x xr).symm.trans ((rows c x cr xr).trans ⟨?_,fun xb => .inr ⟨good,xb⟩⟩)
    rintro (⟨yes,_⟩|⟨_,xb⟩)
    · exact (good yes).elim
    · exact xb

include basis in
set_option maxHeartbeats 1600000 in
theorem gh_ready_red_iff
    (ca : ∀ x, M.mem x R → (Rd_entry_d c x U ↔ M.mem x A))
    (dd : ∀ x, M.mem x R → (Rd_entry_d d x U ↔ M.mem x D)) :
    GhReadyRed (M:=M) b.w R b.T b.U b.V b.E b.d U c d ↔ WadgeRed (D:=M) b.w R A D := by
  constructor
  · rintro ⟨k,_,good,law⟩
    obtain ⟨h,cont,read⟩ := gh_good_map_graph (b:=b) Z good
    exact ⟨h,(gh_continuous_iff_prefix_map Z basis.reals basis.finite).mp cont,fun x xr y yr xy =>
      (ca x xr).symm.trans ((law x xr y yr ((read x xr y yr).mpr xy)).trans (dd y yr))⟩
  · rintro ⟨h,map,law⟩
    obtain ⟨k,kr,good,read⟩ := gh_good_map_code Z basis
      ((gh_continuous_iff_prefix_map Z basis.reals basis.finite).mpr map)
    exact ⟨k,kr,good,fun x xr y yr rd =>
      (ca x xr).trans ((law x xr y yr ((read x xr y yr).mp rd)).trans (dd y yr).symm)⟩

include basis in
theorem gh_ready_table_of_rows (rows : GhReadyRows b R B U) (edges : GhReadyStrictRows b R U C) :
    GhReadyRealTable (M:=M) b.w R B U C := by
  refine ⟨?_,?_,?_⟩
  · intro A _ h
    apply gh_ready_row_rep Z basis rows
    rcases h with lt|rfl
    · exact lt.1
    · exact reduces_refl Z basis.reals
  · intro c A cr _ ca lt
    exact lt.2 (gh_ready_row_bound Z basis rows cr ca)
  · intro c d A D cr dr _ _ ca dd
    exact (edges c d cr dr).trans (and_congr (gh_ready_red_iff Z basis ca dd)
      (not_congr (gh_ready_red_iff Z basis dd ca)))

#print axioms gh_ready_table_of_rows

end UltimateL.Intro.RankMarker
