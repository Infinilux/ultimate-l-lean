import UltimateL_WoodinStrength
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # Restriction of ultrapowers to sets carrying predicates -/
namespace UltimateL.Sealing.SC
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ δ α β X Y V A A₀ U e ν L F K R b N d S i θ H : M.Domain}

/-- Predicate graphs are taken to predicate graphs: quantify over the
entire target, not just points in the range of the embedding. -/
theorem predicate_image {V' A' a a' Q Q' : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (tn : M.TransitiveSet N)
    (mx : Smem_d I b X R) (mn : Smem_d I d N S) (mp : Smap_d I ω b d X N i)
    (src : Spred_d I a V A Q) (aa : Rd_entry_d a a' i)
    (vv : Rd_entry_d V V' i) (ab : Rd_entry_d A A' i)
    (qq : Rd_entry_d Q Q' i) : Spred_d I a' V' A' Q' := by
  have mdl := ep_set_model_image_l Z hw tx tn mx mn mp src.1 aa vv qq
  have sub := (mp.subset_l Z hw tx tn mx mn ab vv).mp src.2.1
  let φ : Formula 1 3 := Formula.forallMem .newest (Formula.forallMem (.bound 1)
    (.iff (rd_entry0_m (.bound 1) .newest (.bound 3))
      (.disj (.mem (.bound 1) .newest)
        (.conj (Formula.extensionalEq (.bound 1) .newest) (.mem (.bound 1) (.bound 4))))))
  have tr := smap_delta_l I Z hw tx tn mx mn mp φ (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed])
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (.disj (.mem ..)
      (.conj (.atom ..) (.mem ..))))))
    ⟨Fin.cases V (Fin.cases Q (fun _ => A)),fun _ => A⟩
    ⟨Fin.cases V' (Fin.cases Q' (fun _ => A')),fun _ => A'⟩
    (Fin.cases vv (Fin.cases qq (fun _ => ab)))
  simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,rd_entry0_sat_l Z.1,
    Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_extensionalEq_iff_eq Z.1] at tr
  have edges := tr.mp (fun x hx y hy => ⟨fun h => ((src.2.2 x y).mp h).2.2,
    fun h => (src.2.2 x y).mpr ⟨hx,hy,h⟩⟩)
  refine ⟨mdl,sub,fun x y => ⟨fun h => ?_,fun h => (edges x h.1 y h.2.1).mpr h.2.2⟩⟩
  obtain ⟨hx,hy⟩ := mdl.2.2.2 x y h
  exact ⟨hx,hy,(edges x hx y hy).mp h⟩

/-- The identity of the predicate on a subdomain is preserved at
all points of the image of that subdomain. -/
theorem image_trace {T B B₀ : M.Domain} (hw : M.IsOmega ω)
    (tx : M.TransitiveSet X) (tn : M.TransitiveSet N)
    (mx : Smem_d I b X R) (mn : Smem_d I d N S) (mp : Smap_d I ω b d X N i)
    (ut : Rd_entry_d U T i) (ab : Rd_entry_d A B i) (a₀b₀ : Rd_entry_d A₀ B₀ i)
    (ag : ∀ x, M.mem x U → (M.mem x A ↔ M.mem x A₀)) :
    ∀ x, M.mem x T → (M.mem x B ↔ M.mem x B₀) := by
  let φ : Formula 1 3 := Formula.forallMem .newest
    (.iff (.mem .newest (.bound 2)) (.mem .newest (.bound 3)))
  have tr := smap_delta_l I Z hw tx tn mx mn mp φ (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed])
    (.forallMem _ (.iff (.mem ..) (.mem ..)))
    ⟨Fin.cases U (Fin.cases A (fun _ => A₀)),fun _ => A⟩
    ⟨Fin.cases T (Fin.cases B (fun _ => B₀)),fun _ => B⟩
    (Fin.cases ut (Fin.cases ab (fun _ => a₀b₀)))
  simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff] at tr
  exact tr.mp ag

/-- Restrict a membership elementary map to a set carrying a predicate.
No standardness assumption on the formula codes, or arbitrary closure
assumption on the application of the map to predicates, is required. -/
theorem restrict_predicate {μ K' D B : M.Domain}
    (src : Ep_source_d I ω κ K X R) (tgt : Ep_source_d I ω μ K' N S)
    (mx : Smem_d I b X R) (mn : Smem_d I d N S) (mp : Smap_d I ω b d X N i)
    (rx : V_d I θ X) (lt : M.IsLimitOrdinal θ)
    (nv : ∃ x, M.mem x V) (av : M.MemberSubset A V)
    (vd : Rd_entry_d V D i) (ab : Rd_entry_d A B i) :
    ∃ f, M.IsRestrictionOf I f i V ∧ Spred_emb_d I ω V A D B f := by
  have vx := mp.1.1.input_mem_of_pairMember vd
  obtain ⟨a,Q,p⟩ := spred_exists_l I Z nv av
  have qx := v_relation_mem_l I rx lt vx (F := Q) (fun q hq => by
    obtain ⟨x,y,h⟩ := p.1.2.2.1 q hq
    obtain ⟨xx,yy⟩ := p.1.2.2.2 x y ⟨q,h,hq⟩
    exact ⟨x,xx,y,yy,h⟩)
  have ax := ZF.v_kpair_mem_l Z lt rx vx qx (p := a) p.1.1
  obtain ⟨t,_,at'⟩ := mp.1.1.2.2 a ax
  obtain ⟨T,_,qt⟩ := mp.1.1.2.2 Q qx
  have p' := predicate_image C src.omega src.transitive tgt.transitive mx mn mp p at' vd ab qt
  obtain ⟨f,hf,fm⟩ := ep_set_restriction_l Z src tgt mx mn mp p.1 p'.1 vd qt
  exact ⟨f,hf,a,Q,t,T,p,p',fm⟩

/-- A regular source carrying the extender lifts to a transitive
collapsed ultrapower with its own sequence and satisfaction apparatus. -/
theorem lift_short (short : Ex_short_d I ω κ L F)
    (src : Ep_source_d I ω κ K X R) :
    ∃ b d N S i K', Smem_d I b X R ∧ Smem_d I d N S ∧
      It_ultra_d I ω κ L F b d i ∧ Smap_d I ω b d X N i ∧ Ep_source_d I ω ω K' N S := by
  obtain ⟨J,O,Z₀,D,p,T,V₀,q,c,C₀,Q₀,system,limit,code,_,_,_,b,t,N,e,_,d,S,i,
    hm,ht,ct,_,wc,bij,hn,he,_,_,_,hi,comp,K',target⟩ := short.limit_l C src
  exact ⟨b,d,N,S,i,K',hm,hn,⟨X,R,N,S,J,O,Z₀,D,p,T,V₀,q,c,C₀,Q₀,t,e,hm,hn,
    system,limit,code,wc,bij,he,ht,ct,hi,hi.1.1.1.1,fun x y => (comp x y).trans
      ⟨And.right,fun ⟨E,hxE,hEy⟩ => ⟨ht.1.1.input_mem_of_pairMember hxE,E,hxE,hEy⟩⟩⟩,hi,target⟩

/-- Recover the rank image in the ambient ultrapower as an actual
ultrapower of its lower cut, including its graph. -/
theorem cut_exists
    (short : Ex_short_d I ω κ L F)
    (src : Ep_source_d I ω κ K H R) (mx : Smem_d I b H R) (mn : Smem_d I d N S)
    (high : It_ultra_d I ω κ L F b d i)
    (rh : V_d I θ H) (lh : M.IsLimitOrdinal θ)
    (ah : M.mem α θ) (rx : V_d I α X) (reg : M.IsRegularCardinal I α) (kx : M.mem κ X) :
    ∃ K' R' b' N' d' S' i', Ep_source_d I ω κ K' X R' ∧ Smem_d I b' X R' ∧
      Smem_d I d' N' S' ∧ It_ultra_d I ω κ L F b' d' i' ∧
      M.IsRestrictionOf I i' i X ∧ M.mem N' N ∧ Rd_entry_d X N' i := by
  have xh := ZF.v_mem_l I Z rx rh ah
  obtain ⟨B,G,bh,gh,cert,_⟩ := vr_source_l Z rh lh ah rx
  have vr : Vr_d H α X := ⟨B,G,bh,gh,fun t _ => cert t⟩
  have fam := short.measures.source_l (ZF.modelsKP Z) (fun _ D _ _ => ZF.exists_powerSet Z D) H
  obtain ⟨_,K₀,b₀,R₀,β,D,d₀,S₀,j,cut,m₀,_,ab,dn,rd,_,md,low',res,_⟩ :=
    it_ultra_rank_l C src fam (short.coherent.source_l I H) mx mn high xh vr
      (sc_regular_l Z reg H) kx short.critical.1
  have mp := high.elementary_l Z mx.1 mn.1
  have tn := high.transitive_l Z mn.1
  obtain ⟨B',bn,img⟩ := mp.1.1.2.2 X xh
  have eq := Vr_d.unique_l Z tn bn dn
    ((mp.hierarchy_l Z src.omega src.transitive tn mx mn ab img).mp vr) rd
  exact ⟨K₀,R₀,b₀,D,d₀,S₀,j,cut,m₀,md,low',res,dn,eq ▸ img⟩

/-- Cutting at a regular rank yields the same ultrapower as taking
the extender on that rank directly. In particular this identifies
*graphs*, not just the order type of the images. -/
theorem cut_agreement {K' R' b' N' d' S' i' : M.Domain}
    (short : Ex_short_d I ω κ L F)
    (src : Ep_source_d I ω κ K H R) (mx : Smem_d I b H R) (mn : Smem_d I d N S)
    (high : It_ultra_d I ω κ L F b d i)
    (cut : Ep_source_d I ω κ K' X R') (mx' : Smem_d I b' X R') (mn' : Smem_d I d' N' S')
    (low : It_ultra_d I ω κ L F b' d' i')
    (rh : V_d I θ H) (lh : M.IsLimitOrdinal θ)
    (ah : M.mem α θ) (rx : V_d I α X) (reg : M.IsRegularCardinal I α) :
    M.IsRestrictionOf I i' i X ∧ M.mem N' N ∧ Rd_entry_d X N' i := by
  obtain ⟨_,R₀,b₀,D,d₀,_,j,_,m₀,md,low',res,dn,img⟩ :=
    cut_exists C short src mx mn high rh lh ah rx reg cut.cardinal_mem
  obtain ⟨eq,eq'⟩ := smem_unique_l I Z.1 m₀ mx'
  subst b₀ R₀
  obtain ⟨eq,_,eq'⟩ := it_ultra_unique_l Z cut
    (short.measures.source_l (ZF.modelsKP Z) (fun _ D _ _ => ZF.exists_powerSet Z D) X)
    mx' md mn' low' low
  subst D j
  exact ⟨res,dn,img⟩

end UltimateL.Sealing.SC
