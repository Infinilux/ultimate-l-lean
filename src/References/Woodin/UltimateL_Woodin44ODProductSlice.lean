import UltimateL_Woodin44ODSharedGeneric

/-! A local point already yields a generic over HOD[S]. Project a
specific HOD[S] product dense family below the chosen second condition.
The first-coordinate projection belongs to HOD[S], whereas the resulting
slice need only belong to L[S,d]. A *single* L[S,d]-generic second
coordinate therefore works simultaneously for every local point. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal UltimateL.Sealing UltimateL.Intro
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCjFirstSlice / ghCjFirstSlice_m (p I₀ D j V) in M using Z, Z.1, J :=
  ⟪∀ i, i ∈ V ↔ i ∈ I₀ ∧ ∃ r ∈ I₀, rd_entry0_sat_l(i,r,D) ∧ GhCjStronger(p,r,j)⟫

include Z
theorem gh_cj_product_local_slice {p I₀ F D : M.Domain}
    (hi : Hb_d p I₀) (hd : Hb_d p D)
    (hit : ∀ V, Hb_d p V → M.MemberSubset V I₀ →
      (∀ i, M.mem i I₀ → ∃ j, M.mem j V ∧ GhCjStronger Z p j i) →
      ∃ i, M.mem i F ∧ M.mem i V)
    (dense : ∀ i j, M.mem i I₀ → M.mem j I₀ → ∃ k l,
      M.mem k I₀ ∧ M.mem l I₀ ∧ GhCjStronger Z p k i ∧
      GhCjStronger Z p l j ∧ Rd_entry_d k l D) :
    ∃ V, (∀ q, M.mem q V ↔ M.mem q I₀ ∧ ∃ i, M.mem i F ∧ Rd_entry_d i q D) ∧
      ∀ j, M.mem j I₀ → ∃ q, M.mem q V ∧ GhCjStronger Z p q j := by
  obtainₛ V,vr := ⟪q ∈ I₀ | ∃ i ∈ F, rd_entry0_sat_l(i,q,D)⟫
  refine ⟨V,vr,?_⟩
  intro j ji
  obtainₛ C,cr := ⟪i ∈ I₀ | ∃ r ∈ I₀, rd_entry0_sat_l(i,r,D) ∧ GhCjStronger(p,r,j)⟫ using J
  have spec : GhCjFirstSlice Z p I₀ D j C := cr
  have oc : Ob_d p C := by
    let φ : UnarySchema 4 := ⟨closedₛ ghCjFirstSlice_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
    let ρ : Env M 4 := ⟨fun i => [p,I₀,D,j].get i,fun _ => p⟩
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_parameter_l Z p)
      (Fin.cases (oa_bracket_l.mp (ha_oa_l hi)) (Fin.cases (oa_bracket_l.mp (ha_oa_l hd))
      (Fin.cases (oa_bracket_l.mp (ha_oa_l (ha_trans_l hi ji))) (fun i => i.elim0)))))
    intro A
    have sat : φ.denote ρ A ↔ GhCjFirstSlice Z p I₀ D j A := by
      simp only [φ,schema_eval,ghCjFirstSlice_sat_l Z]; rfl
    exact sat.trans ⟨fun h => Z.1.eq_of_same_members A C fun i => (h i).trans (spec i).symm,
      fun e => e.symm ▸ spec⟩
  have hc : Hb_d p C := ha_of_members_l Z (oa_bracket_l.mpr oc)
    (fun i ic => ha_trans_l hi (((cr i).mp ic).1))
  obtain ⟨i,fi,ic⟩ := hit C hc (fun k kc => ((cr k).mp kc).1) (by
    intro a ai
    obtain ⟨b,c,bi,ci,ba,cj,bc⟩ := dense a j ai ji
    exact ⟨b,(cr b).mpr ⟨bi,c,ci,bc,cj⟩,ba⟩)
  obtain ⟨_,q,qi,iq,qj⟩ := (cr i).mp ic
  exact ⟨q,(vr q).mpr ⟨qi,i,fi,iq⟩,qj⟩

/-- One locally generic H works for *every* internal point-filter F,
simultaneously, on every relative-HOD dense subset of the product.
No generic-extension enumeration or H uniform in the choice of L. -/
theorem gh_cj_shared_coordinate_hits {p I₀ F D S : M.Domain} {H : M.Domain → Prop}
    (g : Generic_d M I₀ S I₀ H)
    (edge : ∀ i j, Entry_d M i j S ↔ M.mem i I₀ ∧ M.mem j I₀ ∧ GhCjStronger Z p i j)
    (hi : Hb_d p I₀) (hd : Hb_d p D)
    (hit : ∀ V, Hb_d p V → M.MemberSubset V I₀ →
      (∀ i, M.mem i I₀ → ∃ j, M.mem j V ∧ GhCjStronger Z p j i) →
      ∃ i, M.mem i F ∧ M.mem i V)
    (dense : ∀ i j, M.mem i I₀ → M.mem j I₀ → ∃ k l,
      M.mem k I₀ ∧ M.mem l I₀ ∧ GhCjStronger Z p k i ∧
      GhCjStronger Z p l j ∧ Rd_entry_d k l D) :
    ∃ i q, M.mem i F ∧ H q ∧ Rd_entry_d i q D := by
  obtain ⟨V,vr,vd⟩ := gh_cj_product_local_slice Z hi hd hit dense
  obtain ⟨b,bh⟩ := g.inhabited
  obtain ⟨q,qh,qv⟩ := g.meets b bh V (by
    intro j jb
    obtain ⟨r,rv,rj⟩ := vd j jb.1
    have ri := ((vr r).mp rv).1
    exact ⟨r,⟨ri,fun e => KP.mem_irrefl_d K I₀ (e ▸ ri),(edge r j).mpr ⟨ri,jb.1,rj⟩⟩,rv⟩)
  obtain ⟨_,i,fi,iq⟩ := (vr q).mp qv
  exact ⟨i,q,fi,qh,iq⟩


/-- One actual H through an arbitrary local q works *simultaneously*
for all reals a of L[S,d] and for every HOD[S]-product dense set.
The quantified H is an internal set of the original ambient model. -/
theorem gh_cj_one_generic_all_points {w R p x T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (po : ∀ i, M.mem i p → M.IsOrdinal i) (xr : M.mem x R)
    (sd : Seed (M:=M) p x T) :
    let N := relativeModel Z T
    let W := la_model_zf_l T Z sd.transitive
    let p' : N.Domain := ⟨p,sd.contains_left Z⟩
    ∃ (v X I₀ S : N.Domain), Baire_d (kp_pair_l (ZF.modelsKP W)) v X ∧
      Hb_d p' I₀ ∧ GhCjCodePool W p' X I₀ ∧
      (∀ i j, Entry_d N i j S ↔ N.mem i I₀ ∧ N.mem j I₀ ∧ GhCjStronger W p' i j) ∧
      Cond_order_d N I₀ S I₀ ∧
      ∀ q, N.mem q I₀ → ∃ H, M.mem q.val H ∧ M.MemberSubset H I₀.val ∧
        Generic_d N I₀ S I₀ (fun i => M.mem i.val H) ∧
        ∀ a, N.mem a X → ∃ F, (∀ i, N.mem i F ↔ N.mem i I₀ ∧
          ∃ B, GhCjODMin W p' B i ∧ N.mem a B) ∧
          ∀ D, Hb_d p' D →
            (∀ i j, N.mem i I₀ → N.mem j I₀ → ∃ k l,
              N.mem k I₀ ∧ N.mem l I₀ ∧ GhCjStronger W p' k i ∧
              GhCjStronger W p' l j ∧ Rd_entry_d k l D) →
            ∃ i j, N.mem i F ∧ M.mem j.val H ∧ Rd_entry_d i j D := by
  let N := relativeModel Z T
  let W := la_model_zf_l T Z sd.transitive
  let p' : N.Domain := ⟨p,sd.contains_left Z⟩
  let inner := la_inner_l Z sd.transitive
  let e : FullMap N M := ⟨Subtype.val,inner.inj,inner.full⟩
  obtain ⟨v,X,I₀,_,_,bx,hi,codes,_,_,_,ic,_,_,point⟩ :=
    gh_cj_actual_product_dense_envelope Z real ad dc po xr sd
  obtain ⟨S,edge,O⟩ := gh_cj_code_order W codes
  have CL := gh_cj_real_ordinal_seed_zfc Z real.1 po (fn0_of_function_l K ((real.2 x).mp xr)) sd
  refine ⟨v,X,I₀,S,bx,hi,codes,edge,O,?_⟩
  intro q qi
  obtain ⟨H,qH,hsub,g⟩ := gh_cj_common_second_generic Z CL e bx.1 O qi real ad dc ic
  refine ⟨H,qH,hsub,g,?_⟩
  intro a ax
  obtain ⟨F,fr,hit⟩ := point a ax
  exact ⟨F,fr,fun D hd dense => gh_cj_shared_coordinate_hits W g edge hi hd hit dense⟩

#print axioms gh_cj_one_generic_all_points

#print axioms gh_cj_product_local_slice
#print axioms gh_cj_shared_coordinate_hits
end UltimateL.Intro.RankMarker


