import UBScaleGoodShCounted
import UBScaleImageBranchComplete
import UBScaleGroundSoundness
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {φ : Formula 1 3} {hc : φ.FreeClosed} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ (richShellSuite φ hc) v α V d S P c R σ)
    (hw : M.IsOmega w) (transT : M.TransitiveSet T)
variable {Q Qr D U a₀ a : M.Domain} (O : Cond_order_d M Q Qr Q)
    (qT : M.mem Q T) (qrT : M.mem Qr T) (wT : M.mem w T) (uT : M.mem U T)
    (aP : M.mem a₀ P) (aσ : Rd_entry_d a₀ a σ)
    (product : M.IsCartesianProduct I D w w)
    (pool : ∀ τ, M.mem τ U ↔ ∃ b, M.mem b Q ∧ Ck_bound_d Q b D τ)
include C in
private theorem product_ne {A B D : M.Domain} (prod : M.IsCartesianProduct I D A B)
    (an : ∃ a, M.mem a A) (bn : ∃ b, M.mem b B) : ∃ d, M.mem d D := by
  obtain ⟨a,ha⟩ := an
  obtain ⟨b,hb⟩ := bn
  obtain ⟨d,p⟩ := I.total a b
  exact ⟨d,(prod d).mpr ⟨a,ha,b,hb,p⟩⟩
include C in
theorem actual_left_map {Y H d : M.Domain}
    (prod : M.IsCartesianProduct I Y w H)
    (fd : M.IsSetFunctionFromTo I d Y w)
    (read : ∀ y a h, M.mem y Y → KPair_d M y a h → Rd_entry_d y a d) :
    Tp_left_d I Y w d := by
  refine ⟨fd,fun y a=>⟨?_,?_⟩⟩
  · intro ya
    have yy := fd.input_mem_of_pairMember ya
    obtain ⟨z,_,h,_,pair⟩ := (prod y).mp yy
    have eq := fd.1.2 y z a (read y z h yy pair) ya
    exact ⟨yy,h,eq ▸ pair⟩
  · rintro ⟨yy,h,p⟩
    exact read y a h yy p
set_option maxHeartbeats 3500000 in
include C h hw transT O qT qrT wT uT aP aσ product pool in
theorem native_signed_tree_factory_l
    (sign : Bool) (qNonempty : ∃ b, M.mem b Q)
    {L fgood : M.Domain}
    (spaceGood : Fseq_space_d I w P L) (ff : M.IsSetFunctionFromTo I fgood L P)
    (avoid : ∀ s, M.MemberSubset s P → M.CardinalLessOrEqual I s w →
      Fs_closed_d I w fgood s → ¬ BadRoot φ sign s Q Qr w a₀ a) :
    ∃ H Y F S, (∃ h, M.mem h H) ∧ M.IsCartesianProduct I Y w H ∧
      Fseq_space_d I w Y F ∧ Tree_d F S ∧
      (∀ x, Tp_projection_d I w w Y F S x →
        (if sign then Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ
          else ¬ Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ)) ∧
      (∀ {G : M.Domain → Prop} (gen : Generic_d M Q Qr Q G) {b : M.Domain} (_gb : G b),
        let E := extension_l M Z Q Qr Q G
        let ZE := ZFC.models_zf_l (preserves_zfc_l O C gen)
        ∀ (e : CheckedMap M E), (∀ a t, Check_d M b a t → Qval_d M Q Qr Q G t (e.map a)) →
          ∀ x, Fn0_d (e.map w) (e.map w) x →
          (if sign then Formula.satisfies (⟨fun i=>[e.map w,e.map a,x].get i,fun _=>e.map w⟩ : Env E 3) φ
            else ¬ Formula.satisfies (⟨fun i=>[e.map w,e.map a,x].get i,fun _=>e.map w⟩ : Env E 3) φ) →
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map Y) (e.map F) (e.map S) x) := by
  obtain ⟨u,C₀,L₀,T₀,E₀,K₀,ssk⟩ := ssk_exists_l I C hw c ⟨a₀,aP⟩
  have eq : L₀=L := Z.1.eq_of_same_members _ _ (fun p=>(ssk.params p).trans (spaceGood p).symm)
  subst L₀
  obtain ⟨Tgood,Egood,Kgood,Wₛ,Ds,J,Ys,ds,hs,Fs,As,sh,countGood⟩ :=
    goodSh_counted_l C hw h.model.1 ssk ff
  obtain ⟨Zg,Yg,dg,hg,lg,rg,Fg,Ag,gn⟩ := gn_tree_exists_l Z hw P Q Qr
  obtain ⟨id,identity⟩ := ZF.exists_identityBijection Z I w
  have idP := (fn0_of_function_l (ZF.modelsKP Z) identity.1.1).mono_target_l (fun i iw=>h.transitive w (h.seed w wT) i iw)
  let args : Fin 2 → M.Domain := fun i=>[w,a₀].get i
  obtain ⟨Cparam,params,fixed,nats⟩ := jt_params_finite_l Z hw (h.seed Q qT) (h.seed Qr qrT)
    idP args (Fin.cases (h.seed w wT) (Fin.cases aP (fun i=>i.elim0)))
  have natC i (iw : M.mem i w) : ∃ k, Rd_entry_d k i Cparam := by
    obtain ⟨k,_,ki⟩ := identity.2 i iw
    exact nats k i ki
  obtain ⟨ZZ,W,Y,a',b',c',d',l,r,F,A,joint⟩ :=
    jt_tree_l Z (C:=Cparam) hw sh.left gn.left gn.right gn.condition sh.sequences gn.sequences sh.tree gn.tree
  obtain ⟨de,df,Zn,Wn,Hn,an,bn,cn,dn,ln,rn,Yn,dx,dh,Fn,An,link⟩ := nr_link_l Z hw joint Qr
  obtain ⟨Aa,signed⟩ := s3_tree_l Z (signedQueryForce_closed φ hc sign) link.tree a₀
  have pP : ∃ x, M.mem x P := ⟨a₀,aP⟩
  obtain ⟨o,_,ow⟩ := hw.1.1
  have wne : ∃ x, M.mem x w := ⟨o,ow⟩
  have ysne := product_ne C sh.letters pP wne
  have ygne := product_ne C gn.outer pP (product_ne C gn.inner qNonempty wne)
  have yne := product_ne C joint.letters.pair₃ (product_ne C joint.letters.pair₁ ysne ygne)
    (product_ne C joint.letters.pair₂ wne wne)
  have Hne := product_ne C link.tree.letters.auxiliary.pair₃
    (product_ne C link.tree.letters.auxiliary.pair₁ yne wne)
    (product_ne C link.tree.letters.auxiliary.pair₂ wne wne)
  have left := actual_left_map C link.tree.letters.product link.tree.letters.query (fun y a h hy pr =>
    (link.tree.letters.read y a h hy pr).1)
  refine ⟨Hn,Yn,Fn,Aa,Hne,link.tree.letters.product,link.tree.sequences,signed.tree,?_,?_⟩
  · intro x hit
    obtain ⟨q,fq,branch,proj⟩ := hit
    exact good_branch_ground_sign Z hc sign hw h.model h.transitive O sh gn joint link signed params
      (fixed 0) (fixed 1) natC fq branch ((left.projection_l I Z fq).mpr proj) avoid
  · intro G gen b gb
    dsimp only
    intro e ec x real ans
    let ZE := ZFC.models_zf_l (preserves_zfc_l O C gen)
    obtain ⟨q,fq,branch,rec⟩ := image_signed_branch_complete_l C h hw transT O qT qrT wT uT aP aσ product pool
      gen gb e ec real sign sh countGood gn joint link signed params ans
    exact ⟨q,fq,branch,((left.image_l Z ZE e.map e.inj e.full).projection_l _ ZE fq).mp rec⟩
#print axioms native_signed_tree_factory_l
end UltimateL.HODSeat.UBScaleSource
