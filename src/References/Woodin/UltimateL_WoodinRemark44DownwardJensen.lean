import UltimateL_WoodinLevel
import UltimateL_WoodinRemark44RealHull
import UltimateL_WoodinDescentHelpers
import UltimateL_WoodinPartialLevel
import YesMetaZFC.Model.SetTheory.Internal.Collapse
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
 
/-! Downward OD condensation into an actual below-Θ relative Jensen level.
The result does not define OD upwards by existentially choosing a seed. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.SetTheory.Internal
open UltimateL.Intro.RankMarker
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

private theorem reflected_ordinal {ω c d U V T B j a q : M.Domain}
    (hω : M.IsOmega ω) (trU : M.TransitiveSet U) (trB : M.TransitiveSet B)
    (memU : Smem_d I c U T) (memB : Smem_d I d B V)
    (jF : Smap_d I ω d c B U j) (aq : M.PairMember I a q j)
    (oq : M.IsOrdinal q) : M.IsOrdinal a := by
  let pa : (smdl_structure_l I (R := V) memB.1.2.1).Domain :=
    ⟨a,jF.1.1.input_mem_of_pairMember aq⟩
  let pq : (smdl_structure_l I (R := T) memU.1.2.1).Domain :=
    ⟨q,jF.1.1.output_mem_of_pairMember aq⟩
  let ρ : Env (smdl_structure_l I (R := V) memB.1.2.1) 1 := ⟨fun _ => pa,fun _ => pa⟩
  let η : Env (smdl_structure_l I (R := T) memU.1.2.1) 1 := ⟨fun _ => pq,fun _ => pq⟩
  have tr := smap_source_l I Z hω memB.1 memU.1 jF (KP.ord0_m .newest)
    (KP.ord0_m_freeClosed _ rfl) ρ η (fun _ => aq)
  have l : Formula.satisfies ρ (KP.ord0_m .newest) ↔ M.IsOrdinal a :=
    (smem_delta_image_l I memB trB (KP.ord0_delta_l .newest) ρ).trans
      (KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l (@Subtype.val M.Domain (fun v => M.mem v B)) ρ) .newest)
  have r : Formula.satisfies η (KP.ord0_m .newest) ↔ M.IsOrdinal q :=
    (smem_delta_image_l I memU trU (KP.ord0_delta_l .newest) η).trans
      (KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l (@Subtype.val M.Domain (fun v => M.mem v U)) η) .newest)
  exact l.mp (tr.mpr (r.mpr oq))

/-- Unique ordinal definitions pull through the *actual* inverse
Mostowski elementary map, whenever that map fixes the defined real. -/
theorem definedOn_elementary_preimage {ω c d U V T B j a q x : M.Domain}
    (hω : M.IsOmega ω) (trU : M.TransitiveSet U) (trB : M.TransitiveSet B)
    (memU : Smem_d I c U T) (memB : Smem_d I d B V)
    (jF : Smap_d I ω d c B U j) (aq : M.PairMember I a q j)
    (xx : M.PairMember I x x j) (oq : M.IsOrdinal q)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (law : ∀ y, M.mem y U → ∀ z,
      Formula.satisfies (((⟨fun i => [q,z].get i,fun _ => q⟩ : Env M 2).push y).push U)
        (lr_rel_m φ .newest (fun i => .bound i.succ.castSucc)) ↔ y = x) :
    DefinedOn (M := M) B x := by
  have ax := jF.1.1.input_mem_of_pairMember aq
  have qx := jF.1.1.output_mem_of_pairMember aq
  have hx := jF.1.1.input_mem_of_pairMember xx
  refine ⟨hx,a,reflected_ordinal Z hω trU trB memU memB jF aq oq,ax,φ,cl,?_⟩
  intro y hy z
  obtain ⟨y',hy',yy⟩ := jF.1.1.2.2 y hy
  let neB : Nonempty {p : M.Domain // M.mem p B} := ⟨⟨a,ax⟩⟩
  let neU : Nonempty {p : M.Domain // M.mem p U} := ⟨⟨q,qx⟩⟩
  let ρ : Env (rt_model_l B neB) 2 := ⟨Fin.cases ⟨y,hy⟩ fun _ => ⟨a,ax⟩,fun _ => ⟨a,ax⟩⟩
  let η : Env (rt_model_l U neU) 2 := ⟨Fin.cases ⟨y',hy'⟩ fun _ => ⟨q,qx⟩,fun _ => ⟨q,qx⟩⟩
  have lB := sc_relative_sat_l trB neB φ cl ρ
    (((⟨fun i => [a,z].get i,fun _ => a⟩ : Env M 2).push y).push B)
    .newest (fun i => .bound i.succ.castSucc) rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have lU := sc_relative_sat_l trU neU φ cl η
    (((⟨fun i => [q,z].get i,fun _ => q⟩ : Env M 2).push y').push U)
    .newest (fun i => .bound i.succ.castSucc) rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have sat := (smem_formula_l I memB neB φ ρ).trans
    ((smap_source_l I Z hω memB.1 memU.1 jF φ cl
      ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩ (Fin.cases yy (fun _ => aq))).trans
      (smem_formula_l I memU neU φ η).symm)
  exact lB.trans (sat.trans (lU.symm.trans ((law y' hy' z).trans
    ⟨fun eq => jF.1.2 y x x (eq ▸ yy) xx,fun eq => jF.1.1.1.2 y y' x yy (eq ▸ xx)⟩)))


variable (J₀ : kpair_convention_l.Interpretation M) in
private set_predicate InsertChart_d / insertChart_m (R J a b f r x) in M using J₀ :=
  ⟪∃ p ∈ R, ∃ q ∈ R, Rp_d(J,p,q,r) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(p,b) ∧ rd_entry0_sat_l(q,x,f)) ∨
      ((¬ Formula.satisfies_extensionalEq_iff_eq(p,b)) ∧ Formula.satisfies_extensionalEq_iff_eq(x,a)))⟫

theorem real_cover_insert {ω R A f a : M.Domain}
    (real : Baire_d I ω R) (fF : M.IsSetFunctionFromTo I f R A) (fO : M.IsSetSurjectiveOnto I f R A) :
    ∃ N, (∀ x, M.mem x N ↔ M.mem x A ∨ x = a) ∧
      ∃ g, M.IsSetFunctionFromTo I g R N ∧ M.IsSetSurjectiveOnto I g R N := by
  obtainₛ N,hN := ⟪A ∪ {a}⟫
  obtain ⟨J,j⟩ := npair_exists_l I Z real.1
  obtain ⟨b,bR,b',b'R,ne⟩ := UltimateL.Intro.Remark44.distinct Z real
  obtainₛ (point) g,gF,edge := ⟪r ∈ R ↦ x ∈ N | insertChart_sat_l(R,J,a,b,f,r,x)⟫ using I
  case value =>
    intro r hr
    obtain ⟨p,q,pF,qF,pq⟩ := rp_decode_l I Z j ((real.2 r).mp hr)
    have pr := (real.2 p).mpr pF
    have qr := (real.2 q).mpr qF
    have un {p' q'} (pr' : M.mem p' R) (qr' : M.mem q' R) (law : Rp_d I J p' q' r) :=
      rp_injective_l I Z.1 j pF qF ((real.2 p').mp pr') ((real.2 q').mp qr') pq law
    by_cases bq : p = b
    · obtain ⟨x,xA,qx⟩ := fF.2.2 q qr
      refine ⟨x,(hN x).mpr (.inl xA),⟨p,pr,q,qr,pq,.inl ⟨bq,qx⟩⟩,?_⟩
      rintro y ⟨p',pr',q',qr',pq',h⟩
      obtain ⟨rfl,rfl⟩ := un pr' qr' pq'
      exact h.elim (fun hy => fF.1.2 q x y qx hy.2) (fun n => (n.1 bq).elim)
    · refine ⟨a,(hN a).mpr (.inr rfl),⟨p,pr,q,qr,pq,.inr ⟨bq,rfl⟩⟩,?_⟩
      rintro y ⟨p',pr',q',qr',pq',h⟩
      obtain ⟨rfl,rfl⟩ := un pr' qr' pq'
      exact h.elim (fun hy => (bq hy.1).elim) (fun n => n.2.symm)
  refine ⟨N,hN,g,gF,fun x hx => ?_⟩
  rcases (hN x).mp hx with xA | rfl
  · obtain ⟨q,qr,qx⟩ := fO x xA
    obtain ⟨r,rF,bq⟩ := rp_exists_l I Z j ((real.2 b).mp bR) ((real.2 q).mp qr)
    have rR := (real.2 r).mpr rF
    exact ⟨r,rR,(edge r x).mpr ⟨rR,b,bR,q,qr,bq,.inl ⟨rfl,qx⟩⟩⟩
  · obtain ⟨r,rF,bq⟩ := rp_exists_l I Z j ((real.2 b').mp b'R) ((real.2 b).mp bR)
    have rR := (real.2 r).mpr rF
    exact ⟨r,rR,(edge r x).mpr ⟨rR,b',b'R,b,bR,bq,.inr ⟨ne.symm,rfl⟩⟩⟩

/-- Downward OD witnesses with internal real size: preserve the actual
transitive seed, its elements, and the defined real, while the ordinal
parameter may change. The witness is transitive and real-surjected;
this theorem does not identify it with an actual Jensen level. -/
theorem downward_definition_real_surj_at_real {ω R S F U x : M.Domain}
    (real : Baire_d I ω R) (trS : M.TransitiveSet S)
    (fF : M.IsSetFunctionFromTo I F R S) (fO : M.IsSetSurjectiveOnto I F R S)
    (trU : M.TransitiveSet U) (seedU : M.mem S U) (xS : M.mem x S)
    (uL : ∀ y, M.mem y U → La_d S y)
    (defn : DefinedOn (M := M) U x) :
    ∃ B G, ∃ (_ : M.TransitiveSet B) (sB : M.mem S B),
      M.IsSetFunctionFromTo I G R B ∧ M.IsSetSurjectiveOnto I G R B ∧ DefinedOn (M := M) B x ∧
      (∀ (ψ : Formula 1 1), ψ.FreeClosed →
        (Formula.satisfies (⟨fun _ => ⟨S,sB⟩,fun _ => ⟨S,sB⟩⟩ : Env (rt_model_l B ⟨⟨S,sB⟩⟩) 1) ψ ↔
          Formula.satisfies (⟨fun _ => ⟨S,seedU⟩,fun _ => ⟨S,seedU⟩⟩ : Env (rt_model_l U ⟨⟨S,seedU⟩⟩) 1) ψ)) ∧
      ∃ (xB : M.mem x B) (xU : M.mem x U), ∀ (ψ : Formula 1 1), ψ.FreeClosed →
        (Formula.satisfies (⟨fun _ => ⟨x,xB⟩,fun _ => ⟨x,xB⟩⟩ : Env (rt_model_l B ⟨⟨S,sB⟩⟩) 1) ψ ↔
          Formula.satisfies (⟨fun _ => ⟨x,xU⟩,fun _ => ⟨x,xU⟩⟩ : Env (rt_model_l U ⟨⟨S,seedU⟩⟩) 1) ψ) := by
  obtain ⟨xU,q,oq,qU,φ,cl,law⟩ := defn
  have core := trU S seedU
  obtain ⟨A₁,memA₁,g₁,g₁F,g₁O⟩ := real_cover_insert Z (a := S) real fF fO
  obtain ⟨A,memA,g,gF,gO⟩ := real_cover_insert Z (a := q) real g₁F g₁O
  have aU : M.MemberSubset A U := by
    intro y hy
    exact ((memA y).mp hy).elim (fun h => ((memA₁ y).mp h).elim (core y)
      (fun e => e.symm ▸ seedU)) (fun e => e.symm ▸ qU)
  have subA : M.MemberSubset S A := fun y hy => (memA y).mpr (.inl ((memA₁ y).mpr (.inl hy)))
  have sA := (memA S).mpr (.inl ((memA₁ S).mpr (.inr rfl)))
  have qA := (memA q).mpr (.inr rfl)
  obtain ⟨c,T,model,mem⟩ := smdl_membership_l I Z (X := U) ⟨x,xU⟩
  let native : Smem_d I c U T := ⟨model,mem⟩
  obtain ⟨C,codes⟩ := scode_exists_l I Z real.1
  obtain ⟨z,k,f,i,sg,sz,_,_⟩ := source_compile_l I Z real.1 (.falsum : Formula 1 0)
    (by simp only [Definitional.Formula.FreeClosed])
  have cne : ∃ y, M.mem y C := ⟨z,(codes z).mpr ⟨k,f,i,sz⟩⟩
  obtain ⟨H,d,Q,intoH,⟨h,gHF,gHO⟩,sub,el⟩ := real_elementary_hull_surj Z real trS fF fO
    model codes cne uL aU (subA x xS) ⟨g,gF,gO⟩
  have seedH : M.MemberSubset S H := fun y hy => intoH y (subA y hy)
  obtain ⟨B,P,tB,iso,lawP⟩ := mc_collapse_l (ZF.models_kpi_l Z)
    ((selem_sigma1_sub_l I Z real.1 native sub el).extensional_l Z.1 trU)
  obtain ⟨e,V,j,memB,_,_,inv,el'⟩ := mc_smaps_l Z real.1 iso (smem_sub_l I native sub)
  have jF := el'.target_sub_l I Z.1 sub el
  have pB := iso.bijection_l (ZF.modelsKP Z)
  obtain ⟨y,_,xy⟩ := pB.1.1.2.2 x (seedH x xS)
  have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) trS seedH xS ((lawP x y).mp xy).2
  subst y
  have xx : M.PairMember I x x j := (inv x x).mpr xy
  obtain ⟨a,_,qa⟩ := pB.1.1.2.2 q (intoH q qA)
  have aq : M.PairMember I a q j := (inv q a).mpr qa
  obtain ⟨s,sB,ss⟩ := pB.1.1.2.2 S (intoH S sA)
  have eS := mc_fixed_subset_l (ZF.models_kpi_l Z) trS seedH
    (fun y hy => hy) ((lawP S s).mp ss).2
  subst s
  obtainₛ G,GF,read := ⟪P ∘ h⟫ via gHF,pB.1.1
  refine ⟨B,G,tB,sB,GF,?_,definedOn_elementary_preimage Z real.1 trU tB native memB jF aq xx oq φ cl law,?_,?_⟩
  · intro y hy
    obtain ⟨v,vH,vy⟩ := pB.2 y hy
    obtain ⟨r,rR,rv⟩ := gHO v vH
    exact ⟨r,rR,(read r y).mpr ⟨rR,v,rv,vy⟩⟩
  · intro ψ cl
    let ρ : Env (rt_model_l B ⟨⟨S,sB⟩⟩) 1 := ⟨fun _ => ⟨S,sB⟩,fun _ => ⟨S,sB⟩⟩
    let η : Env (rt_model_l U ⟨⟨S,seedU⟩⟩) 1 := ⟨fun _ => ⟨S,seedU⟩,fun _ => ⟨S,seedU⟩⟩
    exact (smem_formula_l I memB _ ψ ρ).trans
      ((smap_source_l I Z real.1 memB.1 native.1 jF ψ cl ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩
        (fun _ => (inv S S).mpr ss)).trans (smem_formula_l I native _ ψ η).symm)
  · have xB := jF.1.1.input_mem_of_pairMember xx
    refine ⟨xB,xU,?_⟩
    intro ψ cl
    let ρ : Env (rt_model_l B ⟨⟨S,sB⟩⟩) 1 := ⟨fun _ => ⟨x,xB⟩,fun _ => ⟨x,xB⟩⟩
    let η : Env (rt_model_l U ⟨⟨S,seedU⟩⟩) 1 := ⟨fun _ => ⟨x,xU⟩,fun _ => ⟨x,xU⟩⟩
    exact (smem_formula_l I memB _ ψ ρ).trans
      ((smap_source_l I Z real.1 memB.1 native.1 jF ψ cl ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩
        (fun _ => xx)).trans (smem_formula_l I native _ ψ η).symm)

theorem downward_definition_real_surj {ω R S F U x : M.Domain}
    (real : Baire_d I ω R) (trS : M.TransitiveSet S)
    (fF : M.IsSetFunctionFromTo I F R S) (fO : M.IsSetSurjectiveOnto I F R S)
    (trU : M.TransitiveSet U) (seedU : M.mem S U) (xS : M.mem x S)
    (uL : ∀ y, M.mem y U → La_d S y)
    (defn : DefinedOn (M := M) U x) :
    ∃ B G, ∃ (_ : M.TransitiveSet B) (sB : M.mem S B),
      M.IsSetFunctionFromTo I G R B ∧ M.IsSetSurjectiveOnto I G R B ∧ DefinedOn (M := M) B x ∧
      ∀ (ψ : Formula 1 1), ψ.FreeClosed →
        (Formula.satisfies (⟨fun _ => ⟨S,sB⟩,fun _ => ⟨S,sB⟩⟩ : Env (rt_model_l B ⟨⟨S,sB⟩⟩) 1) ψ ↔
          Formula.satisfies (⟨fun _ => ⟨S,seedU⟩,fun _ => ⟨S,seedU⟩⟩ : Env (rt_model_l U ⟨⟨S,seedU⟩⟩) 1) ψ) := by
  obtain ⟨B,G,tr,sB,fn,onto,df,seed,_⟩ := downward_definition_real_surj_at_real Z real trS fF fO
    trU seedU xS uL defn
  exact ⟨B,G,tr,sB,fn,onto,df,seed⟩

set_predicate JensenReady_d / jensenReady_m (S) in M :=
  ⟪(∃ e, ∀ y ∈ e, ⊥) ∧
    (∀ a, KP.ord0_native_sat_l(a) →
      ((∃ b, KP.succ0_sat_l(b,a)) ∧ (∃ Y, Relative.ja_value_sat_l(S,a,Y)))) ∧
    (∀ x, ∃ a Y, KP.ord0_native_sat_l(a) ∧ Relative.ja_value_sat_l(S,a,Y) ∧ x ∈ Y)⟫

theorem jensen_ready_of_self {S : M.Domain} (all : ∀ x, La_d S x) :
    JensenReady_d S := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  refine ⟨KP.exists_empty k, ?_, ?_⟩
  · intro a ha
    obtain ⟨b,_,suc⟩ := KP.ordinal_successor_l k ((KP.ord0_iff_l k).mp ha)
    exact ⟨⟨b,suc⟩,ja_value_exists_l S K a⟩
  · intro x
    obtain ⟨a,Y,lev,hx⟩ := all x
    exact ⟨a,Y,(KP.ord0_iff_l k).mpr lev.1,lev.2,hx⟩

set_option maxHeartbeats 1400000 in
/-- Transitivity and the first-order Jensen-ready condition identify the
carrier exactly as the relative level indexed by its actual ordinals. -/
theorem jensen_ready_limit_height {S B : M.Domain}
    (trB : M.TransitiveSet B) (hSB : M.mem S B)
    (ready : JensenReady_d (M := rt_model_l B (show Nonempty {x // M.mem x B} from ⟨⟨S,hSB⟩⟩))
      ⟨S,hSB⟩) :
    ∃ β, M.IsLimitOrdinal β ∧ (∀ a, M.mem a β ↔ M.mem a B ∧ M.IsOrdinal a) ∧
      Ja_d (M := M) S β B := by
  let ne : Nonempty {x // M.mem x B} := ⟨⟨S,hSB⟩⟩
  let N := rt_model_l B ne
  have ext := rt_model_ext_l Z.1 trB ne
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let inc : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective inc := fun _ _ h => Subtype.ext h
  have full (a : N.Domain) (y : M.Domain) : M.mem y (inc a) ↔ ∃ b, N.mem b a ∧ inc b = y :=
    ⟨fun h => ⟨⟨y,trB a.val a.property y h⟩,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have ordinal (a : N.Domain) : KP.Ord0_d a ↔ M.IsOrdinal a.val := by
    let ρ : Env N 1 := ⟨fun _ => a,fun _ => a⟩
    exact (KP.ord0_native_sat_l ext ρ .newest).symm.trans
      ((delta0_image_l inc inj full (KP.ord0_delta_l .newest) ρ).trans
        (KP.ord0_sat_l k (image_env_l inc ρ) .newest))
  obtainₛ β, hit := ⟪a ∈ B | Ord(a)⟫
  have trβ : M.TransitiveSet β := by
    intro a ha b hb
    obtain ⟨aB,oa⟩ := (hit a).mp ha
    exact (hit b).mpr ⟨trB a aB b hb,oa.mem hb⟩
  have oβ := KP.ordinal_of_transitive_l k trβ (fun a ha => ((hit a).mp ha).2)
  obtain ⟨e,he⟩ := ready.1
  have empty : ∀ x, ¬ M.mem x e.val :=
    fun x hx => he ⟨x,trB e.val e.property x hx⟩ hx
  have eβ := (hit e.val).mpr ⟨e.property,Structure.IsOrdinal.of_no_members empty⟩
  have lim : M.IsLimitOrdinal β := by
    refine ⟨oβ,⟨e.val,eβ⟩,?_⟩
    intro a ha
    obtain ⟨aB,oa⟩ := (hit a).mp ha
    let a₀ : N.Domain := ⟨a,aB⟩
    obtain ⟨⟨b,hb⟩,_⟩ := ready.2.1 a₀ ((ordinal a₀).mpr oa)
    have suc := (rt_successor_l trB ne Z.1 b a₀).mp hb
    exact ⟨b.val,(hit b.val).mpr ⟨b.property,KP.successor_isOrdinal k oa suc⟩,suc.predecessor_mem⟩
  obtain ⟨Y,lev⟩ := ja_value_exists_l S K β
  have eq : Y = B := Z.1.eq_of_same_members Y B fun x => by
    constructor
    · intro h
      obtain ⟨a,ha,L,level,hx⟩ := (ja_limit_l S K lim lev x).mp h
      obtain ⟨aB,oa⟩ := (hit a).mp ha
      let a₀ : N.Domain := ⟨a,aB⟩
      obtain ⟨_,L',hl'⟩ := ready.2.1 a₀ ((ordinal a₀).mpr oa)
      have up : Relative.Ja_value_d S a L'.val  := @ja_value_image_l N M inc inj full ⟨S,hSB⟩ a₀ L' hl'
      have eql := ja_value_unique_l S K level up
      exact trB L'.val L'.property x (eql ▸ hx)
    · intro hx
      obtain ⟨a,L,oa,hl,xx⟩ := ready.2.2 ⟨x,hx⟩
      have up : Relative.Ja_value_d S a.val L.val  := @ja_value_image_l N M inc inj full ⟨S,hSB⟩ a L hl
      exact (ja_limit_l S K lim lev x).mpr
        ⟨a.val,(hit a.val).mpr ⟨a.property,(ordinal a).mp oa⟩,L.val,up,xx⟩
  exact ⟨β,lim,hit,oβ,eq ▸ lev⟩

theorem jensen_ready_transitive_level {S B : M.Domain}
    (trB : M.TransitiveSet B) (hSB : M.mem S B)
    (ready : JensenReady_d (M := rt_model_l B (show Nonempty {x // M.mem x B} from ⟨⟨S,hSB⟩⟩))
      ⟨S,hSB⟩) :
    ∃ β, Ja_d (M := M) S β B := by
  obtain ⟨β,_,_,lev⟩ := jensen_ready_limit_height Z trB hSB ready
  exact ⟨β,lev⟩


/-- A reflecting transitive carrier gives an OD definition on an actual
relative Jensen level whose index is strictly below the internal Θ. -/
theorem downward_definition_jensen_below_theta {ω R S F U x θ : M.Domain}
    (real : Baire_d I ω R) (theta : Theta I R θ) (trS : M.TransitiveSet S)
    (fF : M.IsSetFunctionFromTo I F R S) (fO : M.IsSetSurjectiveOnto I F R S)
    (trU : M.TransitiveSet U) (seedU : M.mem S U) (xS : M.mem x S)
    (uL : ∀ y, M.mem y U → La_d S y)
    (ready : JensenReady_d (M := rt_model_l U (show Nonempty {x // M.mem x U} from ⟨⟨S,seedU⟩⟩))
      ⟨S,seedU⟩)
    (defn : DefinedOn (M := M) U x) :
    ∃ β B, M.mem β θ ∧ Ja_d (M := M) S β B ∧ DefinedOn (M := M) B x := by
  obtain ⟨B,G,trB,sB,gF,gO,df,transfer⟩ := downward_definition_real_surj Z real trS fF fO
    trU seedU xS uL defn
  let ρ : Env (rt_model_l B ⟨⟨S,sB⟩⟩) 1 := ⟨fun _ => ⟨S,sB⟩,fun _ => ⟨S,sB⟩⟩
  let η : Env (rt_model_l U ⟨⟨S,seedU⟩⟩) 1 := ⟨fun _ => ⟨S,seedU⟩,fun _ => ⟨S,seedU⟩⟩
  have t := transfer (jensenReady_m .newest) (jensenReady_m_freeClosed _ rfl)
  have hb := (jensenReady_sat_l (rt_model_ext_l Z.1 trB _) ρ .newest).mp
    (t.mpr ((jensenReady_sat_l (rt_model_ext_l Z.1 trU _) η .newest).mpr ready))
  obtain ⟨β,lev⟩ := jensen_ready_transitive_level Z trB sB hb
  have code := partialRealCode_of_surjection Z (fun _ => id) gF gO
  exact ⟨β,B,partial_level_below_theta Z theta trS lev code,lev,df⟩

/-- The downward condensation direction, inside an actual relative
Jensen universe: an OD real is uniquely definable from an ordinal at
some actual relative level below Θ. No converse for arbitrary seeds
and no lightface Σ²₁ definition are asserted here. -/
theorem od_real_downward_jensen_below_theta {ω R S F x θ : M.Domain}
    (real : Baire_d I ω R) (theta : Theta I R θ)
    (trS : M.TransitiveSet S) (fF : M.IsSetFunctionFromTo I F R S)
    (fO : M.IsSetSurjectiveOnto I F R S) (xS : M.mem x S)
    (all : ∀ y, La_d S y) (od : Od_d (M := M) x) :
    ∃ β B, M.mem β θ ∧ Ja_d (M := M) S β B ∧ DefinedOn (M := M) B x := by
  obtain ⟨q,qx⟩ := (od_code_range_l I Z).mp od
  have oq := od_eval_ordinal_l I Z qx
  obtain ⟨A,hA⟩ := KP.exists_pair (ZF.modelsKP Z) S q
  let code : Lr_formula := ⟨2,decode,decode_closed⟩
  let ready : Lr_formula := ⟨1,jensenReady_m .newest,jensenReady_m_freeClosed _ rfl⟩
  obtain ⟨α,U,v,lim,AU,ref⟩ := ZF.lr_finite_l I Z [code,ready] A
  have trU := v_transitive_l I v
  have sU := trU A AU S ((hA S).mpr (.inl rfl))
  have qU := trU A AU q ((hA q).mpr (.inr rfl))
  have qα := ZF.v_ordinal_height_l Z v oq qU
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  let η : Env (rt_model_l U ⟨⟨S,sU⟩⟩) 1 := ⟨fun _ => ⟨S,sU⟩,fun _ => ⟨S,sU⟩⟩
  have rr : Lr_reflect_d (M := M) (jensenReady_m .newest) U := ref ready (.tail _ (.head _))
  have ofAll := (jensenReady_sat_l Z.1 ρ .newest).mpr (jensen_ready_of_self Z all)
  have inside := (rr ρ (fun _ => sU)).mp ofAll
  have localU := (sc_relative_sat_l trU _ (jensenReady_m .newest) (jensenReady_m_freeClosed _ rfl)
    η (ρ.push U) .newest (fun i => .bound i.succ) rfl (fun i => Fin.cases rfl (fun j => j.elim0) i)).mp inside
  have hU := (jensenReady_sat_l (rt_model_ext_l Z.1 trU _) η .newest).mp localU
  exact downward_definition_jensen_below_theta Z real theta trS fF fO trU sU xS
    (fun y _ => all y) hU (definedOn_of_uniform_witness Z v
      (ref code (List.mem_cons_self ..)) (trU S sU x xS) qα qx)


end UltimateL.Intro.Remark44.Bounded
