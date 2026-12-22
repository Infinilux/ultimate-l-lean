import UltimateL_WoodinHeight

/-! # Woodin witnesses from small elementary embeddings -/
namespace UltimateL.Sealing.SC
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ δ α β X Y V A A₀ U e ν L F K R b N d S i θ H : M.Domain}

/-- Lift the low agreement along one and the same short extender.
Using a rank above δ makes A an element, so the actual restriction
to Vδ is elementary for the predicate A as well as for membership. -/
theorem witness (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal I δ) (st : M.IsStrongLimitCardinal I δ)
    (rv : V_d I δ V) (av : M.MemberSubset A V)
    (ad : M.mem α δ) (regA : M.IsRegularCardinal I α)
    (ra : V_d I α X)
    (ag : ∀ x, M.mem x U → (M.mem x A ↔ M.mem x A₀))
    (low : LowCut C ω κ δ ν X U A₀ A) :
    ∃ N B j W k, Wd_witness_d I ω δ V A κ ν N B j W k := by
  obtain ⟨L,K,F,R,b,N,d,S,i,k,W,T,B,hL,short,src,mx,mn,ul,
    crit,nk,rw,_,ut,a₀b,wt,agree⟩ := low
  obtain ⟨θ,H,rh,wh,rH,dh⟩ := ZFC.v_regular_cover_l I C hw δ
  have dt := ZF.v_ordinal_height_l Z rH reg.isCardinal.1 dh
  have at' := rh.isCardinal.1.transitive δ dt α ad
  have vh := ZF.v_mem_l I Z rv rH dt
  have xv := ZF.v_mem_l I Z ra rv ad
  have tv := v_transitive_l I rv
  have kv := tv X xv κ crit.source
  have kd := ZF.v_ordinal_height_l Z rv crit.ordinal kv
  obtain ⟨R',srcH⟩ := ep_regular_source_l C hw wh rh rH
    (rh.isCardinal.1.transitive δ dt κ kd) src.below (src.finite_l (ZF.modelsKP Z))
  obtain ⟨b',d',N',S',i',K',mh,mn',ul',mp,tgt⟩ := lift_short C short srcH
  obtain ⟨ri,_,_⟩ := cut_agreement C short srcH mh mn' ul' src mx mn ul rH rh.isLimitOrdinal
    at' ra regA
  obtain ⟨_,_,_,D,_,_,_,srcV,mv,md,uld,_,_,vd⟩ :=
    cut_exists C short srcH mh mn' ul' rH rh.isLimitOrdinal dt rv reg kv
  obtain ⟨td,dv,dd⟩ := rank_height C wd reg st rv hL short srcV mv md uld
  obtain ⟨B',_,ab⟩ := mp.1.1.2.2 A (v_subset_mem_l I rH vh av)
  obtain ⟨f,hf,emb⟩ := restrict_predicate C srcH tgt mh mn' mp rH rh.isLimitOrdinal
    ⟨κ,kv⟩ av vd ab
  have into {x y} (h : Rd_entry_d x y i) := ((ri.2 x y).mp h).2
  have sub := (mp.subset_l Z hw srcH.transitive tgt.transitive mh mn' (into ut) vd).mp
    (tv X xv U ((ri.2 U T).mp ut).1 |> fun hu => tv U hu)
  have trace := image_trace C hw srcH.transitive tgt.transitive mh mn' mp (into ut) ab (into a₀b) ag
  have crit' : Wd_crit_d I V f κ k :=
    ⟨crit.ordinal,kv,crit.ordinal_image,(hf.2 κ k).mpr ⟨kv,into crit.image⟩,crit.moved,
     fun x hx => (hf.2 x x).mpr ⟨tv κ kv x hx,into (crit.fixed x hx)⟩⟩
  exact ⟨D,B',f,W,k,td,dv,dd,rw,fun x hx => sub x (wt x hx),emb,crit',nk,
    fun x hx => ((agree x hx).symm.trans (trace x (wt x hx)).symm)⟩

section

variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)

/-- The property to reflect in the supercompact ultrapower.
The quantifiers range over sets, and the elementary map quantifies over
the model's own internal formula codes. -/
set_predicate Small_d / small_m (ω δ V A) in M using J :=
  ⟪∃ α ∈ δ, ∃ κ ∈ α, ∃ X Y e P Q U A₀,
     ω ∈ α ∧ shd_regular(α) ∧ Formula.satisfies_isStrongLimitCardinal_iff(α) ∧
     v_sat_l(α,X) ∧ Formula.satisfies_isTransitive_iff(Y) ∧ V ∈ Y ∧
     spred_emb_sat_l(ω,X,P,Y,Q,e) ∧ wd_crit_sat_l(X,e,κ,δ) ∧
     U ∈ X ∧ A₀ ∈ X ∧ Formula.satisfies_orderedPairMem_iff(U,V,e) ∧
     Formula.satisfies_orderedPairMem_iff(A₀,A,e) ∧ (∀ x ∈ U, x ∈ A ↔ x ∈ A₀)⟫

end

/-- The quantifier over ν lies *inside* the choice of a single critical
point κ. Thus this proves full A-strength, not unboundedly many
partially strong critical points. -/
theorem strength (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal I δ) (st : M.IsStrongLimitCardinal I δ)
    (rv : V_d I δ V) (av : M.MemberSubset A V)
    (small' : Small_d I ω δ V A) :
    ∃ κ, M.mem κ δ ∧ Wd_strong_d I ω δ V A κ := by
  obtain ⟨α,ad,κ,ka,X,Y,e,P,Q,U,A₀,wa,regA,stA,ra,hy,vy,mp,crit,ux,ax,uv,aa,ag⟩ := small'
  have kd := reg.isCardinal.1.transitive α ad κ ka
  refine ⟨κ,kd,fun ν hν => ?_⟩
  exact witness C hw wd reg st rv av ad regA ra ag
    (lowCut C hw wd reg st rv wa ka kd regA stA ra hy vy mp crit ux ax uv aa hν)

end UltimateL.Sealing.SC
