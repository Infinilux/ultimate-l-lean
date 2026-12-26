import ColumnZhuBGNativeGeneric
import YesMetaZFC.SetTheory.Stationary.CountableCollapseAbsorption

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M E : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4700000

/-- Narrow concrete prefix increase: absorb one actual earlier bounded
generic into the next collapse block, keeping the literal old prefix
and obtaining a full member embedding preserving every old check.
No full new-DM identity or high moved seed is asserted. -/
theorem zhu_prefix_native_absorb (ZE : E.Models ZF)
    {w κ Q R a B T C S μ A W n k l P U : M.Domain}
    (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (O : Cond_order_d M Q R Q) (OB : Cond_order_d M B T B)
    (top : ∀ q,M.mem q Q→Entry_d M q a R)
    (size : M.CardinalLessOrEqual I Q κ) (hm : M.mem μ κ) (cs : M.CardinalLessOrEqual I C μ)
    (space : Fseq_space_d I w κ B)
    (ord : ∀ p q,Entry_d M p q T↔M.mem p B∧M.mem q B∧M.MemberSubset q p)
    (hk : M.mem k w) (hl : M.mem l w) (succ : M.SuccessorOf l k)
    (row : Entry_d M k κ A) (inh : ∃ x,M.mem x κ)
    (heights : M.IsSetFunctionFromTo I A w W)
    (nl : M.MemberSubset n l) (kn : ¬M.mem k n)
    (short : Fp_prefix_d Z w A n C S) (long : Fp_prefix_d Z w A l P U)
    (ps : M.CardinalLessOrEqual I P κ)
    {G} (g : Generic_d M Q R Q G) (ha : G a)
    (j : M.Domain → (extension_l M Z Q R Q G).Domain) (ji : Function.Injective j)
    (jf : ∀ b x,(extension_l M Z Q R Q G).mem x (j b)↔∃ c,M.mem c b∧j c=x)
    (jc : ∀ x t,Check_d M a x t→Qval_d M Q R Q G t (j x))
    (e : M.Domain→E.Domain) (ei : Function.Injective e)
    (ef : ∀ b x,E.mem x (e b)↔∃ c,M.mem c b∧e c=x)
    {H K} (hit : ∀ x,E.mem x H↔∃ p,G p∧e p=x)
    (subK : E.MemberSubset K (e B))
    (gK : Generic_d (extension_l M Z Q R Q G) (j B) (j T) (j B)
      (Em_generic_d j (fun p=>E.mem (e p) K)))
    {Y : (extension_l M Z Q R Q G).Domain}
    (subY : (extension_l M Z Q R Q G).MemberSubset Y (j C))
    (gY : Generic_d M C S C (fun q=>(extension_l M Z Q R Q G).mem (j q) Y))
    {Hprev : E.Domain}
    (prev : ∀ x,E.mem x Hprev↔∃ p,(extension_l M Z Q R Q G).mem (j p) Y∧e p=x) :
    ∃ H',E.MemberSubset H' (e P)∧
      (∀ q,M.mem q C→((extension_l M Z Q R Q G).mem (j q) Y↔
        ∃ p,E.mem (e p) H'∧Fp_le_d I p q))∧
      Generic_d M P U P (fun p=>E.mem (e p) H')∧
      ∃ f : (extension_l M Z Q R Q G).Domain→(extension_l M Z P U P (fun p=>E.mem (e p) H')).Domain,
        Function.Injective f∧
        (∀ x y,(extension_l M Z P U P (fun p=>E.mem (e p) H')).mem y (f x)↔
          ∃ b,(extension_l M Z Q R Q G).mem b x∧f b=y)∧
        ∀ a,Gval_d M P U P (fun p=>E.mem (e p) H') a (f (j a)) := by
  let V := extension_l M Z Q R Q G
  obtain ⟨H0,hs,hsame,u,ui,uf,ug,uw,uk,U0,K0,ks,OU,uo,g0,f,fi,ff,fcheck⟩ :=
    ct_absorb_prefix_l CM ZE hw card O OB (short.order_l Z) top size hm cs space ord
      g ha j ji jf jc e ei ef hit subK gK subY gY
  let V0 := extension_l M Z C S C H0
  let Z0 := preserves_zf_l (short.order_l Z) Z hs
  have hitprev x : E.mem x Hprev↔∃ p,H0 p∧e p=x :=
    (prev x).trans (exists_congr fun p=>and_congr (hsame p).symm Iff.rfl)
  obtain ⟨H',hsub,hproj,hgen,iso⟩ := ct_tail_absorb_l CM ZE hw hk hl succ row inh heights nl kn short long ps
    hs u ui uf ug uw uk space e ei ef hitprev ks OU uo g0
  obtain ⟨h,hmem,hi,ho,hcheck⟩ := iso
  refine ⟨H',hsub,fun q hq=>(hsame q).symm.trans (hproj q hq),hgen,h∘f,hi.comp fi,?_,?_⟩
  · intro x y
    obtain ⟨v,rfl⟩ := ho y
    exact (hmem v (f x)).symm.trans ((ff x v).trans
      ⟨fun ⟨b,bx,bv⟩=>⟨b,bx,congrArg h bv⟩,
        fun ⟨b,bx,bv⟩=>⟨b,bx,hi bv⟩⟩)
  · intro a
    exact (hcheck a (f (j a))).mp (fcheck a)

#print axioms zhu_prefix_native_absorb
end UltimateL.RouteCol
