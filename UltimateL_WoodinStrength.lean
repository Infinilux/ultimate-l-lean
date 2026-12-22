import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RankAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.EmbeddingSetImage

/-! # Short extenders extracted from rank embeddings (Poveda §3).
The domain of the initial embedding need only be an inaccessible
rank below δ. The support length can exceed this rank. -/
namespace UltimateL.Sealing.SC
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ δ α β X Y V A A₀ U e ν L F K : M.Domain}

/-- A short extender derived from a map with no requirement that the
length L belong to its domain. Both finite tuples and ω-sequences from L
are small in the *target*, by Vδ ∈ Y. -/
theorem short_of_embedding {P Q : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I δ) (rv : V_d I δ V)
    (ra : V_d I α X) (lim : M.IsLimitOrdinal α)
    (hy : M.TransitiveSet Y) (vy : M.mem V Y)
    (mp : Spred_emb_d I ω X P Y Q e) (crit : Wd_crit_d I X e κ δ)
    (hL : M.mem L δ) (hκL : M.mem κ L) :
    ∃ S F, Fseq_space_d I ω L S ∧ M.MemberSubset S Y ∧
      Es_family_d I e κ L S F ∧ Ex_short_d I ω κ L F := by
  have hωκ := ed_critical_omega_l I Z hw mp (v_transitive_l I ra) hy crit
  have lo := reg.isCardinal.1.mem hL
  have wl : M.MemberSubset ω L := fun x hx =>
    lo.transitive κ hκL x (crit.ordinal.transitive ω hωκ x hx)
  have sub := crit.ordinal_image.transitive L hL
  have into := hy V vy
  obtain ⟨R, hR, rel⟩ := v_relation_cover_l I rv reg.isLimitOrdinal (ZF.v_ordinal_mem_l I Z rv hL)
  have bound {n a} (hn : M.MemberSubset n L) (ha : Fn0_d n L a) : M.mem a R :=
    rel a fun p hp => (ha.1 p hp).elim fun i hi =>
      hi.2.elim fun b hb => ⟨i, hn i hi.1, b, hb⟩
  obtain ⟨S, hS⟩ := ZF.fseq_space_exists_l I Z hw L
  have sy : M.MemberSubset S Y := by
    intro a ha
    obtain ⟨n, hn, f⟩ := (hS a).mp ha
    exact into a (v_transitive_l I rv R hR a
      (bound (fun i hi => wl i (hw.transitive (ZF.modelsKP Z) n hn i hi))
        (fn0_of_function_l (ZF.modelsKP Z) f)))
  obtainₛ G, hG := ⟪ω ⟶ L⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain ⟨D, pow⟩ := ZF.exists_powerSet Z R
  have gy : M.mem G Y := into G (v_transitive_l I rv D (v_power_mem_l I rv reg.isLimitOrdinal hR pow)
    G ((pow G).mpr fun f hf => bound wl (fn0_of_function_l (ZF.modelsKP Z) ((hG f).mp hf))))
  obtain ⟨F, hF⟩ := es_family_exists_l I Z hw hS e κ
  refine ⟨S, F, hS, sy, hF, es_pre_l Z hw ra lim mp hy crit lo hκL sub hS sy hF, ?_⟩
  intro H f hH hf
  exact (ef_common_fiber_l I Z hw ra lim mp hy crit sub hG gy hH
    ((es_fiber_iff_l I (ZF.modelsKP Z) hS hF hH).mp hf)).imp fun _ hg => hg.2

/-- Conclusion on the low domain. The map i need not be elementary
for A as an external predicate: its action on two *members* is enough. -/
def LowCut (ω κ δ ν X U A₀ A : M.Domain) : Prop :=
  ∃ L K F R b N d S i k W T B,
    M.mem L δ ∧ Ex_short_d I ω κ L F ∧ Ep_source_d I ω κ K X R ∧
    Smem_d I b X R ∧ Smem_d I d N S ∧ It_ultra_d I ω κ L F b d i ∧
    Wd_crit_d I X i κ k ∧ M.mem ν k ∧ V_d I ν W ∧ M.MemberSubset W N ∧
    Rd_entry_d U T i ∧ Rd_entry_d A₀ B i ∧ M.MemberSubset W T ∧
    ∀ x, M.mem x W → (M.mem x B ↔ M.mem x A)

/-- A rank embedding with e(U)=Vδ, e(A₀)=A yields, at every requested
ν < δ, an extender of length <δ whose collapsed ultrapower contains Vν
and agrees with A on Vν. -/
theorem lowCut {P Q : M.Domain} (hw : M.IsOmega ω)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (st : M.IsStrongLimitCardinal I δ) (rv : V_d I δ V)
    (wa : M.mem ω α) (ka : M.mem κ α) (kd : M.mem κ δ)
    (regA : M.IsRegularCardinal I α) (stA : M.IsStrongLimitCardinal I α)
    (ra : V_d I α X) (hy : M.TransitiveSet Y) (vy : M.mem V Y)
    (mp : Spred_emb_d I ω X P Y Q e) (crit : Wd_crit_d I X e κ δ)
    (ux : M.mem U X) (ax : M.mem A₀ X)
    (uv : Rd_entry_d U V e) (aa : Rd_entry_d A₀ A e)
    (hν : M.mem ν δ) : LowCut C ω κ δ ν X U A₀ A := by
  obtain ⟨L,W,μ,g,ZL,hL,hκL,hνL,hμL,hW,hZL,hg,surj⟩ := er_length_l C hw wd reg st rv kd hν
  obtain ⟨S,F,hS,sy,hF,short⟩ :=
    short_of_embedding C hw reg rv ra regA.isLimitOrdinal hy vy mp crit hL hκL
  obtain ⟨K,hK⟩ := ZF.fseq_space_exists_l I Z hw κ
  obtain ⟨R,source⟩ := ep_regular_source_l C hw wa regA ra ka
    (crit.ordinal.transitive ω short.uncountable) hK
  have sub := crit.ordinal_image.transitive L hL
  have lo := reg.isCardinal.1.mem hL
  obtain ⟨J,O,Z₀,D,p,T,V₀,q,c,C₀,Q₀,system,limit,code,_,_,_,_,len⟩ :=
    Ep_limit_d.factor_l Z source ra regA.isLimitOrdinal mp hy crit sub lo hκL hS sy hF
      (short.limit_l C source)
  have inside (x : M.Domain) (hx : M.mem x ZL) := hy V vy x ((ZF.v_mono_l I Z hZL rv sub) x hx)
  have cov := er_cover_l C source ra regA stA ka mp hy crit sub lo hS sy hF system limit
    hνL hW (fun x hx => inside x ((ZF.v_mono_l I Z hW hZL (lo.transitive ν hνL)) x hx))
    hμL (inside g hg) surj
  obtain ⟨b,d,N,S',i,k,κ',hm,hn,ht,hi,hk,rel,range,triangle,_,_,crit',bound,realizer⟩ := len
  obtain ⟨wn,fix⟩ := mem_embedding_fixed_l Z ht hk rel (v_transitive_l I hW)
    (fun x hx => (range x).mpr (cov x hx))
  obtain ⟨t,f,ht',ct,wc,bij,he,comp⟩ := realizer
  have ultra : It_ultra_d I ω κ L F b d i :=
    ⟨X,R,N,S',J,O,Z₀,D,p,T,V₀,q,c,C₀,Q₀,t,f,hm,hn,system,limit,code,wc,bij,he,ht',ct,hi,
      hi.1.1.1.1, fun x y => (comp x y).trans
        ⟨And.right, fun ⟨E,hxE,hEy⟩ => ⟨ht'.1.1.input_mem_of_pairMember hxE,E,hxE,hEy⟩⟩⟩
  obtain ⟨U',_,hu⟩ := hi.1.1.2.2 U ux
  obtain ⟨B,_,hb⟩ := hi.1.1.2.2 A₀ ax
  have hνδ := crit.ordinal_image.transitive L hL ν hνL
  have subW := ZF.v_mono_l I Z hW rv (crit.ordinal_image.transitive ν hνδ)
  refine ⟨L,K,F,R,b,N,d,S',i,κ',W,U',B,hL,short,source,hm,hn,ultra,crit',
    bound ν hνL,hW,wn,hu,hb,?_,?_⟩
  · exact fun x hx => (rel x U' x V (fix x hx) ((triangle U U' V hu).mpr uv)).mpr (subW x hx)
  · exact fun x hx => rel x B x A (fix x hx) ((triangle A₀ B A hb).mpr aa)

end UltimateL.Sealing.SC
