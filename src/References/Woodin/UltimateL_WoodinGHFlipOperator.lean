import UltimateL_WoodinGHFiniteSupport

/-! Build one internal function on the entire input space.
Its graph is OD, regardless of whether individual inputs are. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

include real th in
theorem gh_numbered_cover (num : GhNumbered Z θ D) : GhPoolCover Z R D := by
  obtain ⟨_,β,bt,H,_,bij⟩ := num
  obtain ⟨μ,f,om,_,bm,ff,onto⟩ := gh_seed_norm Z real th bt
  have sub : M.MemberSubset β μ :=
    bm.elim (fun eq => eq ▸ (fun _ h => h)) om.transitive.memberSubset
  obtainₛ W,b := ⟪R ∪ D⟫
  obtainₛ G,rel,read := ⟪z,U ∈ W | ∃ i, rd_entry0_sat_l(z,i,f) ∧ rd_entry0_sat_l(U,i,H)⟫ using J
  refine ⟨G,⟨rel.1,?_⟩,?_⟩
  · intro z U V zu zv
    obtain ⟨_,_,i,zi,ui⟩ := (read z U).mp zu
    obtain ⟨_,_,j,zj,vj⟩ := (read z V).mp zv
    obtain rfl := ff.1.2 _ _ _ zi zj
    exact bij.1.2 U V i ui vj
  · intro U ud
    obtain ⟨i,ib,ui⟩ := bij.1.1.2.2 U ud
    obtain ⟨z,zr,zi⟩ := onto i (sub i ib)
    exact ⟨z,zr,(read z U).mpr ⟨(b z).mpr (.inl zr),(b U).mpr (.inr ud),i,zi,ui⟩⟩

theorem gh_flip_unique {Q H κ B : M.Domain}
    (a : GhLocalOutput Z w P I Q H κ F p A)
    (b : GhLocalOutput Z w P I Q H κ F p B) : A = B := by
  obtain ⟨_,af⟩ := a.1.1
  obtain ⟨_,bf⟩ := b.1.1
  exact (fn0_function_l K af).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K bf).1.1
    fun s U => (a.2.1 s U).trans (b.2.1 s U).symm

include real ad dc th pt index in
set_option maxHeartbeats 2200000 in
theorem gh_flip_graph_above (num : GhNumbered Z θ D) (ox : Od_d X)
    (fam : GhFamily (M := M) w P I D X) :
    ∃ r, M.mem r θ ∧ ∀ p, M.mem p θ → M.MemberSubset r p →
      ∃ T Y, Fn0_d X Y T ∧ Od_d T ∧
      (∀ F A, Rd_entry_d F A T → GhPresentation (M := M) w p I A ∧
        GhSupported Z w p A ∧ ∀ x, Fn0_d w w x → (GhAccept (M := M) w p A x ↔ ¬ GhAccept (M := M) w P F x)) ∧
      ∀ F A G B s, Rd_entry_d F A T → Rd_entry_d G B T →
        GhAgrees (M := M) s F G → GhAgrees (M := M) s A B := by
  obtain ⟨G,gf,onto⟩ := gh_numbered_cover Z real th num
  obtain ⟨ν,_,pv,wv,vt,_⟩ := gh_reflecting_ranks Z real th pt P
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk w wv
  have pk := ok.transitive ν vk P pv
  obtain ⟨r,rt,alpha⟩ := gh_pool_alphabet Z real th ad dc pt wk kt gf onto
  refine ⟨r,rt,?_⟩
  intro p small rp
  obtainₛ Q,pair := ⟪w × P⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z real.1 Q
  have hw := real.1
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have oi := gh_words_od Z hw ow index
  have oP := od_ordinal_l Z (th.1.mem pt)
  have oQ := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z w (ob_parameter_l Z w) (ob_ordinal_l Z w (th.1.mem pt)) pair)
  have oh := gh_words_od Z hw oQ space
  let φ : BinarySchema 7 := ⟨closedₛ ghLocalOutput_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 1) (.bound 8) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [w,P,I,Q,H,κ,p].get i,fun _ => w⟩
  have sat F A : φ.denote ρ F A ↔ GhLocalOutput Z w P I Q H κ F p A := by
    simp only [φ,schema_read,ghLocalOutput_sat_l Z]
    rfl
  have od : ∀ i, Od_d (ρ.bound i) :=
    Fin.cases ow (Fin.cases oP (Fin.cases oi (Fin.cases oQ (Fin.cases oh
      (Fin.cases (od_ordinal_l Z (th.1.mem kt))
      (Fin.cases (od_ordinal_l Z (th.1.mem small)) (fun i => i.elim0)))))))
  have total F (fx : M.mem F X) : ∃ A, GhLocalOutput Z w P I Q H κ F p A := by
    obtain ⟨fn,h⟩ := (fam F).mp fx
    apply gh_local_flip Z hw dc wk reg weak (th.1.mem pt) pk index pair space h
    intro s n U nw sf su
    obtain ⟨L,B,δ,q,ls,chart,bd⟩ :=
      alpha F (fun _ _ hit => (fn.bound_l hit).2) h.2.1 s n U nw sf su
    exact ⟨L,B,δ,q,ls,chart,fun i hi => rp i (bd i hi)⟩
  obtain ⟨Y,T,tf,ot,read⟩ := gh_table Z φ hw ρ _ sat ox od total
    (fun _ _ _ _ => gh_flip_unique Z)
  refine ⟨T,Y,tf,ot,?_,?_⟩
  · intro F A fa
    have a := ((read F A).mp fa).2
    have pres := ((fam F).mp ((read F A).mp fa).1).2
    exact ⟨a.1,gh_supported_flip Z hw (th.1.mem kt) pres space a,a.2.2.1⟩
  · intro F A F' B s fa gb eq v U vs
    have l := ((read F A).mp fa).2.2.1 v U
    have g := ((read F' B).mp gb).2.2.1 v U
    exact l.trans ((and_congr Iff.rfl
      (gh_local_congr (fun t W tv => eq t W fun i hi => vs i (tv i hi)))).trans g.symm)

include real ad dc th pt index in
set_option maxHeartbeats 2200000 in
theorem gh_flip_graph (num : GhNumbered Z θ D) (ox : Od_d X)
    (fam : GhFamily (M := M) w P I D X) :
    ∃ p T Y, M.mem p θ ∧ Fn0_d X Y T ∧ Od_d T ∧
      (∀ F A, Rd_entry_d F A T → GhPresentation (M := M) w p I A ∧
        GhSupported Z w p A ∧ ∀ x, Fn0_d w w x → (GhAccept (M := M) w p A x ↔ ¬ GhAccept (M := M) w P F x)) ∧
      ∀ F A G B s, Rd_entry_d F A T → Rd_entry_d G B T →
        GhAgrees (M := M) s F G → GhAgrees (M := M) s A B := by
  obtain ⟨r,rt,next⟩ := gh_flip_graph_above Z real ad dc th pt index num ox fam
  obtain ⟨T,Y,h⟩ := next r rt (fun _ h => h)
  exact ⟨r,T,Y,rt,h⟩

#print axioms gh_numbered_cover
#print axioms gh_flip_unique
#print axioms gh_flip_graph
#print axioms gh_flip_graph_above
end UltimateL.Intro.RankMarker
