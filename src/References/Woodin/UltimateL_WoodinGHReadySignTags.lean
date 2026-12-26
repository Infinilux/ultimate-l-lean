import UltimateL_WoodinGHReadyWadgeTable
import UltimateL_WoodinGHMarkedMap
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

/- Pair each ordinary row index with either sign. Out-of-format real
indices read their own ordinary row, so the signed table has no junk. -/
variable {f g P' : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)

set_predicate GhReadyTag / ghReadyTag_m (w R f g U c x) in M :=
  ⟪(∃ a ∈ R, GhCodePair(w,f,g,a,f,c) ∧ rd_entry0_sat_l(a,x,U)) ∨
    (∃ a ∈ R, GhCodePair(w,f,g,a,g,c) ∧ ¬ rd_entry0_sat_l(a,x,U)) ∨
    ((¬ ∃ a ∈ R, GhCodePair(w,f,g,a,f,c) ∨ GhCodePair(w,f,g,a,g,c)) ∧ rd_entry0_sat_l(c,x,U))⟫

theorem ghReadyTag_delta {n} (w R f g U c x : Term n) :
    (ghReadyTag_m w R f g U c x).IsDelta0 := by
  have tag {m} (i j k l a p : Term m) : (ghCodePair_m i j k l a p).IsDelta0 :=
    .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))
  exact .disj (.existsMem _ (.conj (tag ..) (rd_entry0_delta_l ..))) <|
    .disj (.existsMem _ (.conj (tag ..) (.neg (rd_entry0_delta_l ..)))) <|
    .conj (.neg (.existsMem _ (.disj (tag ..) (tag ..)))) (rd_entry0_delta_l ..)

set_predicate GhReadyTagPair / ghReadyTagPair_m (w R f g U p) in M :=
  ⟪∃ c ∈ R, ∃ x ∈ R, kpair0_sat_l(p,c,x) ∧ GhReadyTag(w,R,f,g,U,c,x)⟫

theorem ghReadyTagPair_delta {n} (w R f g U p : Term n) :
    (ghReadyTagPair_m w R f g U p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) (ghReadyTag_delta ..)

def GhReadyTagRows (w R f g U P : M.Domain) :=
  ∀ c x, M.mem c R → M.mem x R → (Rd_entry_d c x P ↔ GhReadyTag (M:=M) w R f g U c x)

include real idx in
set_option maxHeartbeats 1800000 in
theorem gh_ready_tag_positive (ar : M.mem A R) (tag : GhCodePair w f g A f c) :
    GhReadyTag (M:=M) w R f g U c x ↔ Rd_entry_d A x U := by
  have fn y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  refine ⟨?_,fun ax => .inl ⟨A,ar,tag,ax⟩⟩
  rintro (⟨a,ra,other,ax⟩|⟨a,ra,other,_⟩|⟨bad,_⟩)
  · exact (gh_codePair_inj Z idx (fn _ ra) idx.fst (fn _ ar) idx.fst other tag).1 ▸ ax
  · exact (gh_index_distinct Z real.1 idx
      (gh_codePair_inj Z idx (fn _ ar) idx.fst (fn _ ra) idx.snd tag other).2).elim
  · exact (bad ⟨A,ar,.inl tag⟩).elim

include real idx in
set_option maxHeartbeats 1800000 in
theorem gh_ready_tag_negative (ar : M.mem A R) (tag : GhCodePair w f g A g c) :
    GhReadyTag (M:=M) w R f g U c x ↔ ¬ Rd_entry_d A x U := by
  have fn y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  refine ⟨?_,fun ax => .inr (.inl ⟨A,ar,tag,ax⟩)⟩
  rintro (⟨a,ra,other,_⟩|⟨a,ra,other,ax⟩|⟨bad,_⟩)
  · exact (gh_index_distinct Z real.1 idx
      (gh_codePair_inj Z idx (fn _ ra) idx.fst (fn _ ar) idx.snd other tag).2).elim
  · exact (gh_codePair_inj Z idx (fn _ ra) idx.snd (fn _ ar) idx.snd other tag).1 ▸ ax
  · exact (bad ⟨A,ar,.inr tag⟩).elim

include real idx in
set_option maxHeartbeats 2200000 in
theorem gh_ready_tag_rows (lim : M.IsLimitOrdinal β) (ts : M.TransitiveSet S)
    (lev : Ja_d (M:=M) S β T) (rt : M.mem R T) (wt : M.mem w T) (ut : M.mem U T) :
    ∃ P, M.mem P T ∧ GhReadyTagRows (M:=M) w R f g U P := by
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ghReadyTagPair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ ghReadyTagPair_delta .. }
  let ρ : Env M 5 := ⟨fun i => [w,R,f,g,U].get i,fun _ => R⟩
  have tr := Relative.ja_transitive_l S (ZF.models_kpi_l Z) ts lev.2
  have ft := tr R rt f ((real.2 _).mpr (fn0_function_l K idx.fst))
  have gt := tr R rt g ((real.2 _).mpr (fn0_function_l K idx.snd))
  obtain ⟨Q,qt,qr⟩ := (plain_jensen_limit_rud Z lim lev).exists_l K .prod rt rt rt
  obtain ⟨P,pt,law⟩ := plain_jensen_limit_separation Z lim ts lev qt φ ρ
    (Fin.cases wt (Fin.cases rt (Fin.cases ft (Fin.cases gt (Fin.cases ut (fun i => i.elim0))))))
  have read p : φ.toUnarySchema.denote ρ p ↔ GhReadyTagPair (M:=M) w R f g U p := by
    simp only [schema_read,φ,ghReadyTagPair_sat_l Z.1]
    rfl
  refine ⟨P,pt,?_⟩
  intro c x cr xr
  constructor
  · rintro ⟨p,pcx,py⟩
    obtain ⟨a,_,u,_,pau,au⟩ := (read p).mp ((law _).mp py).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pcx pau
    exact au
  · intro cx
    obtain ⟨p,pcx⟩ := J.total c x
    exact ⟨p,pcx,(law p).mpr ⟨(qr p).mpr ⟨c,x,cr,xr,pcx⟩,(read p).mpr ⟨c,cr,x,xr,pcx,cx⟩⟩⟩

#print axioms gh_ready_tag_rows

end UltimateL.Intro.RankMarker
