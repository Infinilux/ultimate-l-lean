import UltimateL_WoodinGHPackedExtension

/-! Real-coded backwards paths for the four-instruction interpreter.
No ambient transitive closure or external induction over naturals is used. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open Pmax
variable {ω R f g : M.Domain} (real : Baire_d J ω R)

set_predicate GhPackedPath / ghPackedPath_m (w R f g z D E p y) in M :=
  ⟪∃ c ∈ R, ∃ n ∈ w, GhPackedRow(w,f,g,c,n,p) ∧
    (∃ r ∈ R, GhPackedRow(w,f,g,c,z,r) ∧ rd_entry0_sat_l(r,y,D)) ∧
    ∀ i ∈ n, ∃ j ∈ w, KP.succ0_sat_l(j,i) ∧ ∃ u ∈ R, ∃ v ∈ R,
      GhPackedRow(w,f,g,c,i,u) ∧ GhPackedRow(w,f,g,c,j,v) ∧ rd_entry0_sat_l(v,u,E)⟫

theorem ghPackedPath_delta {n} (w R f g z D E p y : Term n) :
    (ghPackedPath_m w R f g z D E p y).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (ghPackedRow_delta ..) <| .conj
    (.existsMem _ (.conj (ghPackedRow_delta ..) (rd_entry0_delta_l ..))) <|
    .forallMem _ <| .existsMem _ <| .conj (KP.succ0_delta_l ..) <|
    .existsMem _ <| .existsMem _ <| .conj (ghPackedRow_delta ..) <|
      .conj (ghPackedRow_delta ..) (rd_entry0_delta_l ..)

include real in
theorem gh_packed_path {z D E p y : M.Domain} (idx : Kc_index_d J ω f g)
    (empty : ∀ x, ¬ M.mem x z) (zw : M.mem z ω) (pr : M.mem p R) :
    GhPackedPath ω R f g z D E p y ↔ Rd_entry_d p y D ∨
      ∃ q, M.mem q R ∧ Rd_entry_d p q E ∧ GhPackedPath ω R f g z D E q y := by
  constructor
  · rintro ⟨c,cr,n,nw,end',base,steps⟩
    by_cases ne : ∃ i, M.mem i n
    · obtain ⟨i,iw,si⟩ := real.1.exists_predecessor_of_mem_of_nonempty Z nw ne
      obtain ⟨j,_,sj,q,qr,v,_,qi,vj,vq⟩ := steps i si.predecessor_mem
      obtain rfl := si.eq Z.1 sj
      obtain rfl := gh_packed_row_unique Z end' vj
      exact .inr ⟨q,qr,vq,c,cr,i,iw,qi,base,fun a ai => steps a ((si a).mpr (.inl ai))⟩
    · have eq : n = z := Z.1.eq_of_same_members _ _ fun i =>
        iff_of_false (fun h => ne ⟨i,h⟩) (empty i)
      subst n
      obtain ⟨r,_,rz,ry⟩ := base
      obtain rfl := gh_packed_row_unique Z end' rz
      exact .inl ry
  · rintro (py|⟨q,qr,pq,c,cr,n,nw,last,⟨r,rr,rz,ry⟩,steps⟩)
    · obtain ⟨C,cf,law⟩ := ZF.exists_constantFunction Z J (source := ω) pr
      obtain ⟨d,dr,read⟩ := gh_encode_packed_chart Z real idx cf
      have h := ((read z p).mp ((law z p).mpr ⟨zw,rfl⟩)).2
      exact ⟨d,dr,z,zw,h,⟨p,pr,h,py⟩,fun i iz => (empty i iz).elim⟩
    · obtain ⟨m,sm,mw⟩ := real.1.1.2 n nw
      obtain ⟨d,dr,mp,keep⟩ := gh_packed_extend Z real idx mw cr pr
      have zm := ((real.1.isOrdinal K).mem mw).empty_mem_of_nonempty K
        ⟨n,sm.predecessor_mem⟩ empty
      refine ⟨d,dr,m,mw,mp,⟨r,rr,keep z zm r rz,ry⟩,fun i im => ?_⟩
      rcases (sm i).mp im with h|h
      · obtain ⟨j,jw,sj,u,ur,v,vr,iu,jv,vu⟩ := steps i h
        have jm := gh_succ_below Z ((real.1.isOrdinal K).mem nw) h sj sm
        exact ⟨j,jw,sj,u,ur,v,vr,keep i im u iu,keep j jm v jv,vu⟩
      · obtain rfl := Z.1.eq_of_same_members i n h
        exact ⟨m,mw,sm,q,qr,p,pr,keep i im q last,mp,pq⟩
variable {L : Structure.{0}} (k : L.Models KP) (e : FullMap L M)

include k Z in
theorem gh_image_rows {w A : L.Domain} (full : Baire_d J (e.map w) (e.map A))
    (D E : L.Domain) :
    ∃ U : L.Domain, GhProgramRows (M := M) (e.map A) (e.map D) (e.map E) (e.map U) := by
  obtain ⟨l,r,idx⟩ := kc_index_exists_l Z full.1
  obtain ⟨f,_,rfl⟩ := (e.full A l).mp ((full.2 _).mpr (fn0_function_l K idx.fst))
  obtain ⟨g,_,rfl⟩ := (e.full A r).mp ((full.2 _).mpr (fn0_function_l K idx.snd))
  obtain ⟨z₀,empty,zw⟩ := full.1.1.1
  obtain ⟨z,_,rfl⟩ := (e.full w z₀).mp zw
  let φ : Delta0BinarySchema 7 := {
    code := closedₛ ghPackedPath_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest
    delta0 := deltaₛ ghPackedPath_delta .. }
  let ρ : Env L 7 := ⟨fun i => [w,A,f,g,z,D,E].get i,fun _ => w⟩
  obtain ⟨U,h⟩ := gh_image_relation Z k e φ ρ A A
  have read p y : Rd_entry_d p y (e.map U) ↔ M.mem p (e.map A) ∧ M.mem y (e.map A) ∧
      GhPackedPath (e.map w) (e.map A) (e.map f) (e.map g) (e.map z) (e.map D) (e.map E) p y := by
    rw [h]
    simp only [schema_eval,φ,ghPackedPath_sat_l Z.1]
    rfl
  refine ⟨U,fun p y pr yr => ?_⟩
  rw [read,and_iff_right pr,and_iff_right yr,gh_packed_path Z full idx empty zw pr]
  exact or_congr Iff.rfl (exists_congr fun q => and_congr_right fun qr =>
    and_congr_right fun _ => ((read q y).trans
      ((and_iff_right qr).trans (and_iff_right yr))).symm)

#print axioms ghPackedPath_delta
#print axioms gh_packed_path
#print axioms gh_image_rows
end UltimateL.Intro.RankMarker
