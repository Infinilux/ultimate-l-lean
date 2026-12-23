import UltimateL_WoodinGHReadySignedRows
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

/- Signed cone and both comparisons in the original selected carrier.
The pair (c,x) in P expresses membership of x in the coded set. C
compares the actual rows in strict unsigned Wadge order, E gives the
paired-degree preorder. Both comparisons range over all ambient maps. -/

set_predicate GhReadyEitherPair / ghReadyEitherPair_m (w R F U V E d H p) in M :=
  ⟪∃ c ∈ R, ∃ a ∈ R, kpair0_sat_l(p,c,a) ∧ (GhReadyRed(w,R,F,U,V,E,d,H,c,a) ∨
    GhReadyFlipRed(w,R,F,U,V,E,d,H,c,a))⟫

theorem ghReadyEitherPair_delta {n} (w R F U V E d H p : Term n) :
    (ghReadyEitherPair_m w R F U V E d H p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <|
    .disj (ghReadyRed_delta ..) (ghReadyFlipRed_delta ..)

include Z in
set_option maxHeartbeats 2800000 in
theorem gh_ready_pair_either (lim : M.IsLimitOrdinal β) (ts : M.TransitiveSet S)
    (lev : Ja_d (M:=M) S β T) (rt : M.mem R T)
    (carried : M.mem b.w T ∧ M.mem b.T T ∧ M.mem b.U T ∧ M.mem b.V T ∧ M.mem b.E T ∧ M.mem b.d T)
    (pt : M.mem P T) :
    ∃ E, M.mem E T ∧ ∀ c d, M.mem c R → M.mem d R → (Rd_entry_d c d E ↔
      GhReadyRed (M:=M) b.w R b.T b.U b.V b.E b.d P c d ∨
      GhReadyFlipRed (M:=M) b.w R b.T b.U b.V b.E b.d P c d) := by
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ ghReadyEitherPair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ ghReadyEitherPair_delta .. }
  apply gh_ready_pair_separate Z lim ts lev rt carried pt φ
    (fun c d => GhReadyRed (M:=M) b.w R b.T b.U b.V b.E b.d P c d ∨
      GhReadyFlipRed (M:=M) b.w R b.T b.U b.V b.E b.d P c d)
  intro p
  simp only [schema_read,φ,ghReadyEitherPair_sat_l Z.1]
  rfl

/-- In the original Ready carrier the six real-code basis parameters
exist there, for exactly the same ambient real space and omega. -/
theorem gh_basis_in_actual_ready (real : Baire_d J w R)
    (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet T) (st : M.mem S T)
    (ready : GhReadyAt (M:=M) S T st) :
    M.mem R T ∧ ∃ b : UltimateL.Intro.Wadge.Basis M, b.w = w ∧ b.Valid Z R ∧
      M.mem b.w T ∧ M.mem b.T T ∧ M.mem b.U T ∧ M.mem b.V T ∧ M.mem b.E T ∧ M.mem b.d T := by
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr st ready
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have rt := tr S st R rs
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rt
  obtain ⟨b,basis,carried⟩ := gh_basis_of_native Z real tr st rs wt ready.2.2
  exact ⟨rt,b,basis.reals.1.eq_l Z.1 real.1,basis,carried⟩

def GhSignedRealTable (w R B P C E : M.Domain) : Prop :=
  (∀ X, (∃ c, M.mem c R ∧ GhRowRead (M:=M) R P c X) ↔ EitherReduces (M:=M) w R X B) ∧
  ∀ c d X Y, M.mem c R → M.mem d R → GhRowRead (M:=M) R P c X → GhRowRead (M:=M) R P d Y →
    (Rd_entry_d c d C ↔ WadgeStrict (D:=M) w R X Y) ∧
    (Rd_entry_d c d E ↔ EitherReduces (M:=M) w R X Y)

set_option maxHeartbeats 2400000 in
theorem gh_ready_signed_table (real : Baire_d J w R)
    (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet T) (st : M.mem S T)
    (ready : GhReadyAt (M:=M) S T st) (bt : M.mem B T) :
    ∃ P C E, M.mem P T ∧ M.mem C T ∧ M.mem E T ∧ GhSignedRealTable (M:=M) w R B P C E := by
  obtain ⟨rt,b,eq,basis,carried⟩ := gh_basis_in_actual_ready Z real seed tr st ready
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr st ready
  obtain ⟨U,ut,rows⟩ := gh_ready_pair_rows Z lim seed.transitive lev rt carried bt
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z basis.reals.1
  obtain ⟨P,pt,tag⟩ := gh_ready_tag_rows Z basis.reals idx lim seed.transitive lev rt carried.1 ut
  obtain ⟨C,ct,edges⟩ := gh_ready_rows_comparison Z lim seed.transitive lev rt carried pt
  obtain ⟨E,et,comp⟩ := gh_ready_pair_either Z lim seed.transitive lev rt carried pt
  refine ⟨P,C,E,pt,ct,et,?_⟩
  rw [← eq]
  refine ⟨fun _ => gh_ready_signed_row_exact Z basis idx rows tag,?_⟩
  intro c d X Y cr dr cx dy
  have red := gh_ready_red_iff Z basis cx dy
  exact ⟨(edges c d cr dr).trans (and_congr red (not_congr (gh_ready_red_iff Z basis dy cx))),
    (comp c d cr dr).trans (or_congr red (gh_ready_flip_iff Z basis cx dy))⟩

include Z in
theorem gh_signed_table_of_actual_reductions {E X Y : M.Domain} (real : Baire_d J w R)
    (finite : Fseq_space_d J w w F) (table : GhSignedRealTable (M:=M) w R B P C E)
    (xs : M.MemberSubset X R) (cr : M.mem c R) (dr : M.mem d R)
    (cx : GhRowRead (M:=M) R P c X) (dy : GhRowRead (M:=M) R P d Y) :
    ((∃ a, M.mem a R ∧ GhRowRead (M:=M) R P a X) ↔ GhSignedReducible Z R F X B) ∧
    (Rd_entry_d c d E ↔ GhSignedReducible Z R F X Y) :=
  ⟨(table.1 X).trans (gh_signed_iff_either_reduces Z real finite xs).symm,
    (table.2 c d X Y cr dr cx dy).2.trans (gh_signed_iff_either_reduces Z real finite xs).symm⟩

#print axioms gh_basis_in_actual_ready
#print axioms gh_ready_signed_table
#print axioms gh_signed_table_of_actual_reductions

end UltimateL.Intro.RankMarker
