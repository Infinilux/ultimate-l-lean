import UltimateL_WoodinGHReadyPairRank

/-! If every component has a code in a single level table and a
covering program on a long enough norm is in the level, so is the
entire union. Codes for different components are never chosen jointly.
The program only has to meet every rank with a valid pair. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhReadyGood / ghReadyGood_m (w R f g κ W U F η p) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,p) ∧
    ∃ i ∈ η, rd_entry0_sat_l(a,i,F) ∧ ∃ j ∈ κ, (i ∈ κ → j=i) ∧
      ∀ x ∈ R, rd_entry0_sat_l(b,x,U) ↔ rd_entry0_sat_l(j,x,W)⟫

set_predicate GhReadyRead / ghReadyRead_m (w R f g U V s x) in M :=
  ⟪∃ p ∈ R, rd_entry0_sat_l(s,p,V) ∧ ∃ a ∈ R, ∃ b ∈ R,
    GhCodePair(w,f,g,a,b,p) ∧ rd_entry0_sat_l(b,x,U)⟫

theorem ghReadyRead_delta {n} (w R f g U V s x : Term n) :
    (ghReadyRead_m w R f g U V s x).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (gh_ready_pair_delta ..) (rd_entry0_delta_l ..)))))

set_option maxHeartbeats 1800000 in
theorem gh_ready_union_program {w R f g κ W E η F G U V : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (sub : M.MemberSubset κ η) (ne : ∃ j, M.mem j κ)
    (fn : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (get : ∀ p i, M.mem p R → (Rd_entry_d p i G ↔ GhReadyFirstRank w R f g F p i))
    (cover : ∀ A, (∀ i, M.mem i η → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i G) →
      GhCoverGoal (M:=M) R η G V A)
    (codes : ∀ j, M.mem j κ → ∃ b, M.mem b R ∧
      ∀ x, M.mem x R → (Rd_entry_d b x U ↔ Rd_entry_d j x W))
    (union : GhIndexUnion (M:=M) R W κ E) :
    ∃ s, M.mem s R ∧ ∀ x, M.mem x E ↔ M.mem x R ∧ GhReadyRead w R f g U V s x := by
  have fun0 x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  obtainₛ A,h := ⟪p ∈ R | GhReadyGood(w,R,f,g,κ,W,U,F,η,p)⟫
  have hit i (ie : M.mem i η) : ∃ p, M.mem p R ∧ M.mem p A ∧ Rd_entry_d p i G := by
    obtain ⟨a,ar,ai⟩ := onto i ie
    have choose : ∃ j, M.mem j κ ∧ (M.mem i κ → j=i) := by
      by_cases ik : M.mem i κ
      · exact ⟨i,ik,fun _ => rfl⟩
      obtain ⟨j,jk⟩ := ne
      exact ⟨j,jk,fun t => (ik t).elim⟩
    obtain ⟨j,jk,same⟩ := choose
    obtain ⟨b,br,row⟩ := codes j jk
    obtain ⟨p,pair⟩ := gh_codePair_exists Z real.1 idx (fun0 _ ar) (fun0 _ br)
    have pr := (real.2 p).mpr (fn0_function_l K pair.1)
    exact ⟨p,pr,(h p).mpr ⟨pr,a,ar,b,br,pair,i,ie,ai,j,jk,(fun h => by rw [same h]; exact fun _ => Iff.rfl),row⟩,
      (get p i pr).mpr ⟨a,ar,b,br,pair,ai⟩⟩
  obtain ⟨s,sr,safe,meets⟩ := cover A hit
  refine ⟨s,sr,fun x => (union x).trans (and_congr_right fun xr => ⟨?_,?_⟩)⟩
  · rintro ⟨i,ik,ix⟩
    obtain ⟨p,pr,sp,pi⟩ := meets i (sub i ik)
    obtain ⟨_,a,ar,b,br,pair,k,_,ak,j,_,same,row⟩ := (h p).mp (safe p pr sp)
    obtain ⟨c,cr,d,dr,q,ci⟩ := (get p i pr).mp pi
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (fun0 _ ar) (fun0 _ br) (fun0 _ cr) (fun0 _ dr) pair q
    obtain rfl := fn.1.2 a i k ci ak
    obtain rfl := Z.1.eq_of_same_members _ _ (same ik)
    exact ⟨p,pr,sp,a,ar,b,br,pair,(row x xr).mpr ix⟩
  · rintro ⟨p,pr,sp,a,ar,b,br,pair,bx⟩
    obtain ⟨_,c,cr,d,dr,q,_,_,_,j,jk,_,row⟩ := (h p).mp (safe p pr sp)
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (fun0 _ ar) (fun0 _ br) (fun0 _ cr) (fun0 _ dr) pair q
    exact ⟨j,jk,(row x xr).mp bx⟩

set_option maxHeartbeats 1200000 in
theorem gh_ready_union_separation {w R f g E U V s β S T : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (lev : Ja_d (M:=M) S β T)
    (rt : M.mem R T) (ut : M.mem U T) (vt : M.mem V T)
    (sr : M.mem s R) (law : ∀ x, M.mem x E ↔ M.mem x R ∧ GhReadyRead w R f g U V s x) :
    M.mem E T := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS lev.2
  have ft := tr R rt f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gt := tr R rt g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rt
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ ghReadyRead_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ ghReadyRead_delta .. }
  let ρ : Env M 7 := ⟨fun i => [w,R,f,g,U,V,s].get i,fun _ => w⟩
  obtain ⟨D,dt,rd⟩ := plain_jensen_limit_separation Z lim trS lev rt φ ρ
    (Fin.cases wt (Fin.cases rt (Fin.cases ft (Fin.cases gt (Fin.cases ut
      (Fin.cases vt (Fin.cases (tr R rt s sr) (fun i => i.elim0))))))))
  have eq : D=E := Z.1.eq_of_same_members D E fun x => by
    rw [rd,law]
    simp only [schema_read,φ,ghReadyRead_sat_l Z.1]
    rfl
  exact eq ▸ dt

#print axioms gh_ready_union_program
#print axioms gh_ready_union_separation
end UltimateL.Intro.RankMarker
