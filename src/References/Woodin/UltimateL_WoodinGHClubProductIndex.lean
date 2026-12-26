import UltimateL_WoodinGHClubNumber
import UltimateL_WoodinGHClubPairCode

/-! The product index is a bounded subgraph of the product with ω. Recover
it directly in the same level. -/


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

set_predicate GhClubPairCell / ghClubPairCell_m (w f g X Y E G P t) in M :=
  ⟪∃ p ∈ P, ∃ n ∈ w, kpair0_sat_l(t,p,n) ∧ GhClubPairCode(w,f,g,X,Y,E,G,p,n)⟫

theorem gh_club_cell_delta {n} (w f g X Y E G P t : Term n) :
    (ghClubPairCell_m w f g X Y E G P t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (gh_club_pair_delta ..)))

include Z in
set_option maxHeartbeats 850000 in
theorem gh_club_product_index (hw : M.IsOmega w) (lim : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C)
    (wc : M.mem w C) (idx : Kc_index_d J w f g) (fc : M.mem f C) (gc : M.mem g C)
    (xc : M.mem X C) (yc : M.mem Y C)
    (ec : M.mem E C) (ex : Gs_index_d w X E) (hc : M.mem G C) (gy : Gs_index_d w Y G)
    (pc : M.mem P C) (prod : M.IsCartesianProduct J P X Y) :
    ∃ D, M.mem D C ∧ Gs_index_d w P D := by
  obtain ⟨Q,qc,box⟩ := gh_club_product Z (plain_jensen_limit_rud Z lim lev) pc wc
  let ψ : Delta0UnarySchema 8 := {
    code := closedₛ ghClubPairCell_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ gh_club_cell_delta .. }
  let ρ : Env M 8 := ⟨fun i => [w,f,g,X,Y,E,G,P].get i,fun _ => w⟩
  have par : ∀ i, M.mem (ρ.bound i) C :=
    Fin.cases wc (Fin.cases fc (Fin.cases gc (Fin.cases xc (Fin.cases yc
      (Fin.cases ec (Fin.cases hc (Fin.cases pc (fun i => i.elim0))))))))
  obtain ⟨D,dc,cut⟩ := plain_jensen_limit_separation Z lim tr lev qc ψ ρ par
  have law t : M.mem t D ↔ M.mem t Q ∧ GhClubPairCell w f g X Y E G P t := by
    rw [cut]
    simp only [ψ,schema_eval,ghClubPairCell_sat_l Z.1]
    rfl
  have read p i (h : Rd_entry_d p i D) : GhClubPairCode w f g X Y E G p i := by
    obtain ⟨t,pair,td⟩ := h
    obtain ⟨_,u,_,n,_,pair',code⟩ := (law t).mp td
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact code
  refine ⟨D,dc,⟨fun t h => (box t).mp ((law t).mp h).1,?_,?_⟩,?_⟩
  · intro p pp
    obtain ⟨n,nw,code⟩ := gh_club_pair_exists Z hw idx ex gy prod pp
    obtain ⟨t,pair⟩ := J.total p n
    exact ⟨n,nw,t,pair,(law t).mpr ⟨(box t).mpr ⟨p,pp,n,nw,pair⟩,p,pp,n,nw,pair,code⟩⟩
  · intro p _ i _ j _ pi pj
    exact gh_club_pair_uniq Z idx ex gy (read p i pi) (read p j pj)
  · intro p _ q _ i iw pi qi
    exact gh_club_pair_inj Z idx ex gy iw (read p i pi) (read q i qi)

#print axioms gh_club_cell_delta
#print axioms gh_club_product_index
end UltimateL.Intro.RankMarker
