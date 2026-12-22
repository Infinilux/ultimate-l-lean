import UltimateL_WoodinHCNameQuery

/-! A real-surjected transitive set has an actual set-of-reals
membership code of the precise form used by the HC interpreter.
This direction needs no basis theorem or homogeneity system. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem gh_codePair_exists {ω f g x y : M.Domain} (hw : M.IsOmega ω)
    (idx : Kc_index_d I ω f g) (xf : Fn0_d ω ω x) (yf : Fn0_d ω ω y) :
    ∃ c, GhCodePair ω f g x y c := by
  let k := ZF.modelsKP Z
  let of := hw.isOrdinal k
  obtainₛ (point) c,fc,read := ⟪i ∈ ω ↦ v ∈ ω |
    ∃ a ∈ ω, ∃ b ∈ ω, rd_entry0_sat_l(i,a,x) ∧ rd_entry0_sat_l(i,b,y) ∧
      rd_entry0_sat_l(v,a,f) ∧ rd_entry0_sat_l(v,b,g)⟫ using I
  case value =>
    intro i iw
    obtain ⟨a,aw,ia⟩ := xf.2.1 i iw
    obtain ⟨b,bw,ib⟩ := yf.2.1 i iw
    obtain ⟨v,pair⟩ := oc_pair_exists_l I Z (of.mem aw) (of.mem bw)
    have vw := oc_pair_natural_l I Z hw aw bw pair
    have vf := (idx.read v a b).mpr ⟨aw,bw,pair⟩
    refine ⟨v,vw,⟨a,aw,b,bw,ia,ib,vf.1,vf.2⟩,?_⟩
    rintro z ⟨a',_,b',_,ia',ib',af,bg⟩
    have eqA := (fn0_function_l k xf).1.2 i a a' ia ia'
    have eqB := (fn0_function_l k yf).1.2 i b b' ib ib'
    exact oc_pair_unique_l I Z pair ((idx.read z a b).mp ⟨eqA.symm ▸ af,eqB.symm ▸ bg⟩).2.2
  refine ⟨c,fn0_of_function_l k fc,?_⟩
  intro i iw a aw b bw z zw ia ib iz
  obtain ⟨_,a',_,b',_,ia',ib',af,bg⟩ := (read i z).mp iz
  have eqA := (fn0_function_l k xf).1.2 i a' a ia' ia
  have eqB := (fn0_function_l k yf).1.2 i b' b ib' ib
  exact ⟨eqA ▸ af,eqB ▸ bg⟩

include Z in
theorem gh_codePair_inj {ω f g x y u v c : M.Domain}
    (idx : Kc_index_d I ω f g)
    (xf : Fn0_d ω ω x) (yf : Fn0_d ω ω y)
    (uf : Fn0_d ω ω u) (vf : Fn0_d ω ω v)
    (left : GhCodePair ω f g x y c) (right : GhCodePair ω f g u v c) :
    x = u ∧ y = v := by
  let k := ZF.modelsKP Z
  have digit i (iw : M.mem i ω) :
      (∃ a, Rd_entry_d i a x ∧ Rd_entry_d i a u) ∧
      (∃ b, Rd_entry_d i b y ∧ Rd_entry_d i b v) := by
    obtain ⟨a,aw,ia⟩ := xf.2.1 i iw
    obtain ⟨b,bw,ib⟩ := yf.2.1 i iw
    obtain ⟨a',aw',ia'⟩ := uf.2.1 i iw
    obtain ⟨b',bw',ib'⟩ := vf.2.1 i iw
    obtain ⟨z,zw,iz⟩ := left.1.2.1 i iw
    have l := left.2 i iw a aw b bw z zw ia ib iz
    have r := right.2 i iw a' aw' b' bw' z zw ia' ib' iz
    have eqA := (fn0_function_l k idx.fst).1.2 z a a' l.1 r.1
    have eqB := (fn0_function_l k idx.snd).1.2 z b b' l.2 r.2
    exact ⟨⟨a,ia,eqA.symm ▸ ia'⟩,⟨b,ib,eqB.symm ▸ ib'⟩⟩
  exact ⟨xf.ext_l Z.1 uf (fun i hi => (digit i hi).1),
    yf.ext_l Z.1 vf (fun i hi => (digit i hi).2)⟩

set_predicate GhForwardEdge / ghForwardEdge_m (ω R f g Y F c) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, ∃ x ∈ Y, ∃ y ∈ Y,
    GhCodePair(ω,f,g,a,b,c) ∧ rd_entry0_sat_l(a,x,F) ∧
      rd_entry0_sat_l(b,y,F) ∧ x ∈ y⟫

include Z in
/-- This yields the literal membership column E and its induced
relation on the actual names. Its canonical internal collapse is
the original transitive set Y, with the original surjection. -/
theorem gh_forward_code {ω R f g Y F : M.Domain} (real : Baire_d I ω R)
    (idx : Kc_index_d I ω f g) (tr : M.TransitiveSet Y)
    (fn : M.IsSetFunctionFromTo I F R Y) (onto : M.IsSetSurjectiveOnto I F R Y) :
    ∃ E P, M.MemberSubset E R ∧ M.IsSetRelationOn I P R ∧
      (∀ a b, Rd_entry_d a b P ↔
        M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair ω f g a b c ∧ M.mem c E) ∧
      (∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
        (Rd_entry_d a b P ↔ M.mem x y)) ∧
      Wc_map_d R P Y F := by
  let k := ZF.modelsKP Z
  obtainₛ E,re := ⟪c ∈ R | GhForwardEdge(ω,R,f,g,Y,F,c)⟫
  obtain ⟨P,p,read⟩ := hc_name_edges Z (R := R) (ω := ω) (f := f) (g := g) (E := E)
  have edge (a b x y : M.Domain) (ax : Rd_entry_d a x F) (by' : Rd_entry_d b y F) :
      Rd_entry_d a b P ↔ M.mem x y := by
    have aR := fn.input_mem_of_pairMember ax
    have bR := fn.input_mem_of_pairMember by'
    have xa := fn0_of_function_l k ((real.2 a).mp aR)
    have yb := fn0_of_function_l k ((real.2 b).mp bR)
    constructor
    · intro ab
      obtain ⟨_,_,c,pair,ce⟩ := (read a b).mp ab
      obtain ⟨_,a',aR',b',bR',x',_,y',_,pr,ax',byAux,xy⟩ := (re c).mp ce
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx xa yb
        (fn0_of_function_l k ((real.2 a').mp aR')) (fn0_of_function_l k ((real.2 b').mp bR')) pair pr
      have eqX := fn.1.2 _ _ _ ax' ax
      have eqY := fn.1.2 _ _ _ byAux by'
      exact eqX ▸ (eqY ▸ xy)
    · intro xy
      obtain ⟨c,pair⟩ := gh_codePair_exists Z real.1 idx xa yb
      have cR := (real.2 c).mpr (fn0_function_l k pair.1)
      exact (read a b).mpr ⟨aR,bR,c,pair,(re c).mpr
        ⟨cR,a,aR,b,bR,x,fn.output_mem_of_pairMember ax,y,fn.output_mem_of_pairMember by',pair,ax,by',xy⟩⟩
  refine ⟨E,P,fun c ce => ((re c).mp ce).1,p,read,edge,tr,fn0_of_function_l k fn,onto,?_⟩
  intro a aR x xY ax y yY
  constructor
  · intro yx
    obtain ⟨b,bR,by'⟩ := onto y yY
    exact ⟨b,bR,(edge b a y x by' ax).mpr yx,by'⟩
  · rintro ⟨b,_,ba,by'⟩
    exact (edge b a y x by' ax).mp ba

include Z in
/-- When the real names are an actual surjective presentation, equal
predecessor sets mean equal transitive values, even if the names
themselves are unequal. -/
theorem gh_forward_congr {R P Y F : M.Domain}
    (wf : Wc_map_d R P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b P ↔ M.mem x y))
    (a b : M.Domain) (aR : M.mem a R) (bR : M.mem b R)
    (same : ∀ t, M.mem t R → (Rd_entry_d t a P ↔ Rd_entry_d t b P))
    (p : M.Domain) (pR : M.mem p R) (ap : Rd_entry_d a p P) :
    Rd_entry_d b p P := by
  obtain ⟨x,xY,ax⟩ := wf.function.2.1 a aR
  obtain ⟨y,yY,by'⟩ := wf.function.2.1 b bR
  obtain ⟨z,_,pz⟩ := wf.function.2.1 p pR
  have eq : x = y := Z.1.eq_of_same_members x y fun t => by
    by_cases tY : M.mem t Y
    · obtain ⟨c,cR,ct⟩ := wf.onto t tY
      exact (edge c a t x ct ax).symm.trans ((same c cR).trans (edge c b t y ct by'))
    · exact iff_of_false (fun tx => tY (wf.transitive x xY t tx))
        (fun ty => tY (wf.transitive y yY t ty))
  exact (edge b p y z by' pz).mpr (eq ▸ (edge a p x z ax pz).mp ap)

set_option maxHeartbeats 1500000 in
/-- An actual large-model transitive Jensen-ready level and its OD
definition supply the real set code and the two fixed raw sentences
used by HC elementarity. The source ordinal is not a real parameter
of the interpreted query. -/
theorem gh_forward_jensen_sentences {ω R f g Y F S x : M.Domain} (real : Baire_d I ω R)
    (idx : Kc_index_d I ω f g) (tr : M.TransitiveSet Y)
    (fn : M.IsSetFunctionFromTo I F R Y) (onto : M.IsSetSurjectiveOnto I F R Y)
    (sY : M.mem S Y)
    (ready : JensenReady_d (M := rt_model_l Y ⟨⟨S,sY⟩⟩) ⟨S,sY⟩)
    (defn : DefinedOn (M := M) Y x) :
    ∃ E P, M.MemberSubset E R ∧
      (∀ a b, Rd_entry_d a b P ↔
        M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair ω f g a b c ∧ M.mem c E) ∧
      Wc_map_d R P Y F ∧
      ∃ hne : ∃ a, M.mem a R,
        let L := smdl_structure_l I (R := P) hne
        ∃ s x' : L.Domain, Rd_entry_d s.val S F ∧ Rd_entry_d x'.val x F ∧
          Formula.satisfies (⟨fun _ => s,fun _ => s⟩ : Env L 1) (jensenReady_m .newest) ∧
          RawDefinedAt Z (P := P) hne x' := by
  obtain ⟨E,P,sub,_,read,ep,h⟩ := gh_forward_code Z real idx tr fn onto
  let k := ZF.modelsKP Z
  obtain ⟨ds,dsR,dS⟩ := onto S sY
  obtain ⟨xY,q,oq,qY,φ,cl,law⟩ := defn
  obtain ⟨dx,dxR,dX⟩ := onto x xY
  obtain ⟨dq,dqR,dQ⟩ := onto q qY
  let hne : ∃ a, M.mem a R := ⟨ds,dsR⟩
  let L := smdl_structure_l I (R := P) hne
  let ny : Nonempty {y : M.Domain // M.mem y Y} := ⟨⟨S,sY⟩⟩
  let N := rt_model_l Y ny
  let s : L.Domain := ⟨ds,dsR⟩
  let x' : L.Domain := ⟨dx,dxR⟩
  let q' : L.Domain := ⟨dq,dqR⟩
  obtain ⟨j,jedge,jsurj,truth⟩ := collapse_formula Z hne h (gh_forward_congr Z h ep) ny
  have sv : j s = (⟨S,sY⟩ : N.Domain) := Subtype.ext (fn.1.2 _ _ _ (jedge s) dS)
  have xv : (j x').val = x := fn.1.2 _ _ _ (jedge x') dX
  have qv : j q' = (⟨q,qY⟩ : N.Domain) := Subtype.ext (fn.1.2 _ _ _ (jedge q') dQ)
  let ext := rt_model_ext_l Z.1 tr ny
  refine ⟨E,P,sub,read,h,hne,s,x',dS,dX,?_,q',?_,φ,cl,?_⟩
  · let η : Env N 1 := ⟨fun _ => ⟨S,sY⟩,fun _ => ⟨S,sY⟩⟩
    have eq : image_env_l j (⟨fun _ => s,fun _ => s⟩ : Env L 1) = η :=
      Env.mk.injEq .. |>.mpr ⟨funext (fun _ => sv),funext (fun _ => sv)⟩
    exact (truth (jensenReady_m .newest) (⟨fun _ => s,fun _ => s⟩ : Env L 1)).mpr
      (eq.symm ▸ (jensenReady_sat_l ext η .newest).mpr ready)
  · let η : Env N 1 := ⟨fun _ => ⟨q,qY⟩,fun _ => ⟨q,qY⟩⟩
    have eq : image_env_l j (⟨fun _ => q',fun _ => q'⟩ : Env L 1) = η :=
      Env.mk.injEq .. |>.mpr ⟨funext (fun _ => qv),funext (fun _ => qv)⟩
    let inc : N.Domain → M.Domain := Subtype.val
    have inj : Function.Injective inc := fun _ _ e => Subtype.ext e
    have full (a : N.Domain) (z : M.Domain) : M.mem z (inc a) ↔ ∃ b : N.Domain, N.mem b a ∧ inc b = z :=
      ⟨fun hz => ⟨⟨z,tr a.val a.property z hz⟩,hz,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
    have oh : Formula.satisfies η (KP.ord0_m .newest) :=
      (delta0_image_l inc inj full (KP.ord0_delta_l .newest) η).mpr
        ((KP.ord0_sat_l k (image_env_l inc η) .newest).mpr oq)
    exact (truth (KP.ord0_m .newest) (⟨fun _ => q',fun _ => q'⟩ : Env L 1)).mpr (eq.symm ▸ oh)
  · intro a
    let v : Env N 2 := ⟨Fin.cases (j a) (fun _ => ⟨q,qY⟩),fun _ => ⟨q,qY⟩⟩
    let ρ : Env L 2 := ⟨Fin.cases a (fun _ => q'),fun _ => q'⟩
    let υ : Env L 2 := ⟨Fin.cases a (fun _ => x'),fun _ => q'⟩
    have he : image_env_l j ρ = v :=
      Env.mk.injEq .. |>.mpr ⟨funext (Fin.cases rfl (fun _ => qv)),funext (fun _ => qv)⟩
    have equality : L.SameMembers a x' ↔ (j a).val = x := by
      have hEq := truth (Formula.extensionalEq (.bound 0) (.bound 1)) υ
      rw [Formula.satisfies_extensionalEq_iff,Formula.satisfies_extensionalEq_iff_eq ext] at hEq
      change L.SameMembers a x' ↔ j a = j x' at hEq
      exact hEq.trans ⟨fun e => (congrArg Subtype.val e).trans xv,fun e => Subtype.ext (e.trans xv.symm)⟩
    have ht := sc_relative_sat_l tr ny φ cl v
      (((⟨fun i => [q,q].get i,fun _ => q⟩ : Env M 2).push (j a).val).push Y)
      .newest (fun i => .bound i.succ.castSucc) rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
    have hr := truth φ ρ
    rw [he] at hr
    exact hr.trans (ht.symm.trans ((law (j a).val (j a).property q).trans equality.symm))

#print axioms gh_codePair_exists
#print axioms gh_codePair_inj
#print axioms gh_forward_code
#print axioms gh_forward_congr
#print axioms gh_forward_jensen_sentences
end UltimateL.Intro.RankMarker
