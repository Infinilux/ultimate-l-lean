import UltimateL_WoodinGHReadyWadgeRows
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

/- One Δ₀ separation for the table and one for its strict comparison.
Only the basis and the real space must be in the level, along with B.
The ambient model is ZF; the selected carrier need not be a ZF model. -/

set_predicate GhReadyRowPair / ghReadyRowPair_m (w R F U V E d B p) in M :=
  ⟪∃ c ∈ R, ∃ x ∈ R, kpair0_sat_l(p,c,x) ∧ GhReadyRow(w,R,F,U,V,E,d,B,c,x)⟫

theorem ghReadyRowPair_delta {n} (w R F U V E d B p : Term n) :
    (ghReadyRowPair_m w R F U V E d B p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) (ghReadyRow_delta ..)

set_predicate GhReadyStrictPair / ghReadyStrictPair_m (w R F U V E d H p) in M :=
  ⟪∃ c ∈ R, ∃ a ∈ R, kpair0_sat_l(p,c,a) ∧ GhReadyRed(w,R,F,U,V,E,d,H,c,a) ∧
    ¬ GhReadyRed(w,R,F,U,V,E,d,H,a,c)⟫

theorem ghReadyStrictPair_delta {n} (w R F U V E d H p : Term n) :
    (ghReadyStrictPair_m w R F U V E d H p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <|
    .conj (ghReadyRed_delta ..) (.neg (ghReadyRed_delta ..))

private def gh_ready_pair_env (b : UltimateL.Intro.Wadge.Basis M) (R X : M.Domain) : Env M 8 :=
  ⟨fun i => [b.w,R,b.T,b.U,b.V,b.E,b.d,X].get i,fun _ => R⟩

variable (lim : M.IsLimitOrdinal β) (ts : M.TransitiveSet S)
    (lev : Ja_d (M:=M) S β T) (rt : M.mem R T)
    (carried : M.mem b.w T ∧ M.mem b.T T ∧ M.mem b.U T ∧ M.mem b.V T ∧ M.mem b.E T ∧ M.mem b.d T)

include Z lim ts lev rt carried in
theorem gh_ready_pair_separate {X : M.Domain} (xt : M.mem X T)
    (φ : Delta0UnarySchema 8) (h : M.Domain → M.Domain → Prop)
    (read : ∀ p, φ.toUnarySchema.denote (gh_ready_pair_env b R X) p ↔
      ∃ c, M.mem c R ∧ ∃ x, M.mem x R ∧ KPair_d M p c x ∧ h c x) :
    ∃ Y, M.mem Y T ∧ ∀ c x, M.mem c R → M.mem x R → (Rd_entry_d c x Y ↔ h c x) := by
  obtain ⟨P,pt,pr⟩ := (plain_jensen_limit_rud Z lim lev).exists_l K .prod rt rt rt
  obtain ⟨Y,yt,law⟩ := plain_jensen_limit_separation Z lim ts lev pt φ (gh_ready_pair_env b R X)
    (Fin.cases carried.1 (Fin.cases rt (Fin.cases carried.2.1 (Fin.cases carried.2.2.1
      (Fin.cases carried.2.2.2.1 (Fin.cases carried.2.2.2.2.1
        (Fin.cases carried.2.2.2.2.2 (Fin.cases xt (fun i => i.elim0)))))))))
  refine ⟨Y,yt,?_⟩
  intro c x cr xr
  constructor
  · rintro ⟨p,pcx,py⟩
    obtain ⟨a,_,u,_,pau,au⟩ := (read p).mp ((law _).mp py).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pcx pau
    exact au
  · intro cx
    obtain ⟨p,pcx⟩ := J.total c x
    exact ⟨p,pcx,(law p).mpr ⟨(pr p).mpr ⟨c,x,cr,xr,pcx⟩,(read p).mpr ⟨c,cr,x,xr,pcx,cx⟩⟩⟩

include Z lim ts lev rt carried in
set_option maxHeartbeats 2800000 in
theorem gh_ready_pair_rows (bt : M.mem B T) :
    ∃ U, M.mem U T ∧ GhReadyRows b R B U := by
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ ghReadyRowPair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ ghReadyRowPair_delta .. }
  apply gh_ready_pair_separate Z lim ts lev rt carried bt φ
    (GhReadyRow (M:=M) b.w R b.T b.U b.V b.E b.d B)
  intro p
  simp only [schema_read,φ,ghReadyRowPair_sat_l Z.1]
  rfl

include Z lim ts lev rt carried in
set_option maxHeartbeats 2800000 in
theorem gh_ready_rows_comparison (ut : M.mem U T) :
    ∃ C, M.mem C T ∧ GhReadyStrictRows b R U C := by
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ ghReadyStrictPair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ ghReadyStrictPair_delta .. }
  apply gh_ready_pair_separate Z lim ts lev rt carried ut φ
    (fun c d => GhReadyRed (M:=M) b.w R b.T b.U b.V b.E b.d U c d ∧
      ¬ GhReadyRed (M:=M) b.w R b.T b.U b.V b.E b.d U d c)
  intro p
  simp only [schema_read,φ,ghReadyStrictPair_sat_l Z.1]
  rfl

set_option maxHeartbeats 2000000 in
theorem gh_ready_real_table (real : Baire_d J w R)
    (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet T) (st : M.mem S T)
    (ready : GhReadyAt (M:=M) S T st) (bt : M.mem B T) :
    ∃ U C, M.mem U T ∧ M.mem C T ∧ GhReadyRealTable (M:=M) w R B U C := by
  obtain ⟨β,lim,lev,_,_⟩ := gh_ready_limit Z tr st ready
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have rt := tr S st R rs
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rt
  obtain ⟨b,basis,carried⟩ := gh_basis_of_native Z real tr st rs wt ready.2.2
  obtain ⟨U,ut,rows⟩ := gh_ready_pair_rows Z lim seed.transitive lev rt carried bt
  obtain ⟨C,ct,edges⟩ := gh_ready_rows_comparison Z lim seed.transitive lev rt carried ut
  have eq : b.w = w := basis.reals.1.eq_l Z.1 real.1
  exact ⟨U,C,ut,ct,eq ▸ gh_ready_table_of_rows Z basis rows edges⟩

#print axioms gh_ready_real_table

end UltimateL.Intro.RankMarker
