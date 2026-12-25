import UltimateL_WoodinOrdinaryCharts

/-! The actual finite union map, by bounded separation and the finite
image theorem in the ground. Indices are internal, including when M has
nonstandard finite supports. -/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryTailProof
universe u
variable {M : Structure.{u}}

set_predicate Used / used_m (L p i t) in M :=
  ⟪∃ s, entry_sat_l(i,s,p) ∧ Row(L,i,s,t)⟫

set_predicate Fold / fold_m (L p y) in M :=
  ⟪∀ v, v ∈ y ↔ ∃ i s t, entry_sat_l(i,s,p) ∧ Row(L,i,s,t) ∧ v ∈ t⟫

def FoldGraph (M : Structure.{u}) (P Q L F : M.Domain) : Prop :=
  ∀ p y, Entry_d M p y F ↔ M.mem p P ∧ M.mem y Q ∧ Fold (M:=M) L p y

private noncomputable def usedSchema : BinarySchema 2 :=
  ⟨closedₛ used_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
private def usedEnv (L p : M.Domain) : Env M 2 :=
  ⟨fun i => [L,p].get i,fun _ => L⟩

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ A K P R Q S L F : M.Domain} {α : M.Domain → M.Domain}

include C in
private theorem readUsed (L p i t : M.Domain) :
    usedSchema.denote (usedEnv L p) i t ↔ Used (M:=M) L p i t := by
  simp only [usedSchema,schema_eval,used_sat_l Z.1]
  rfl

include C in
theorem fold_graph_exists (P Q L : M.Domain) : ∃ F, FoldGraph M P Q L F := by
  have zf := Z
  obtain ⟨X,cp⟩ := ZF.exists_cartesianProduct Z I P Q
  obtainₛ F,read := ⟪u ∈ X | ∃ p y, kpair_sat_l(u,p,y) ∧ Fold(L,p,y)⟫
  refine ⟨F,?_⟩
  intro p y
  constructor
  · rintro ⟨u,cu,uf⟩
    obtain ⟨ux,p',y',cp',fold⟩ := (read u).mp uf
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cu cp'
    obtain ⟨p₁,hp,y₁,hy,c₁⟩ := (cp u).mp ux
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cu ((prep_kpair_iff_l Z.1 I _ _ _).mp c₁)
    exact ⟨hp,hy,fold⟩
  · rintro ⟨hp,hy,fold⟩
    obtain ⟨u,cu⟩ := I.total p y
    have c := (prep_kpair_iff_l Z.1 I _ _ _).mp cu
    exact ⟨u,c,(read u).mpr ⟨(cp u).mpr ⟨p,hp,y,hy,cu⟩,p,y,c,fold⟩⟩

variable (d : OrdinaryTable Z w δ A L α) (hi : Levy Z w δ K Q S)
    (graph : FoldGraph M P Q L F)

include d in
theorem fold_blocks (gr : FoldGraph M P Q L F) : OrdinaryBlocks Z w δ F α (Row L) := by
  refine ⟨fun i iw => (d.cuts i iw).1,fun i n iw nw le =>
    Cut.mono (d.cuts i iw).2 (d.cuts n nw).2 le,?_,fun p y h => ((gr p y).mp h).2.2⟩
  intro i u t iw ut
  obtain ⟨j,_,K₀,P₀,S₀,K₁,P₁,S₁,D,V,_,_,_,jw,succ,_,lo,mid,tail,_,_,dense,rows⟩ :=
    d.rows i iw
  exact ⟨j,K₀,P₀,S₀,K₁,P₁,S₁,D,V,jw,succ,lo,mid,tail,
    (dense.domain _ _ ((rows u t).mp ut)).2.1⟩

include d hi in
theorem row_in_levy {i s t : M.Domain} (iw : M.mem i w) (st : Row L i s t) : M.mem t Q := by
  obtain ⟨j,_,_,_,_,_,_,_,_,_,_,_,_,jw,_,_,_,mid,tail,_,_,dense,rows⟩ := d.rows i iw
  have inMid := ((tail.conditions t).mp (dense.domain _ _ ((rows s t).mp st)).2.1).1
  have lt := (d.cuts j jw).1
  obtain ⟨_,incl,edge⟩ := initial_embedding C mid hi (d.ladder.height.mem lt)
    (d.ladder.height.transitive.memberSubset lt) d.ladder.omega
  exact (incl.domain _ _ ((edge t t).mpr ⟨inMid,rfl⟩)).2.2.1

include d in
theorem used_unique {n p i t v : M.Domain} (fp : Fp_at_d I w A n p) (iw : M.mem i w)
    (ut : Used L p i t) (uv : Used L p i v) : t = v := by
  obtain ⟨s,is',st⟩ := ut
  obtain ⟨b,ib,bv⟩ := uv
  have eq := fp.function.2 i b s ib is'
  subst b
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dense,rows⟩ := d.rows i iw
  exact dense.functional _ _ _ ((rows s t).mp st) ((rows s v).mp bv)

include d in
theorem row_exists {n p i s : M.Domain} (fp : Fp_at_d I w A n p) (iw : M.mem i w)
    (ip : Entry_d M i s p) : ∃ t, Row L i s t := by
  obtain ⟨_,κ,_,_,_,_,_,_,_,_,X,_,_,_,_,ik,_,_,_,space,_,dense,rows⟩ := d.rows i iw
  obtain ⟨μ,m,im,mw,fm⟩ := fp.coordinates i s ip
  have eq := d.ladder.seq.1.2 i μ κ im ik
  subst μ
  have sx := (space s).mpr ⟨m,mw,fm⟩
  obtain ⟨t,st⟩ := dense.total s sx (fun e => KP.mem_irrefl_d (ZF.modelsKP Z) X (e ▸ sx))
  exact ⟨t,(rows s t).mpr st⟩

include d hi in
private theorem finite_fold {n p : M.Domain} (fp : Fp_at_d I w A n p) (nw : M.mem n w) :
    ∃ y, Finite_d I w y ∧ Fold (M:=M) L p y := by
  have hw := d.ladder.omega
  have iw i (h : M.mem i n) := (hw.isOrdinal (ZF.modelsKP Z)).transitive n nw i h
  have zf := Z
  obtainₛ T,read := ⟪t ∈ Q | ∃ i ∈ n, Used(L,p,i,t)⟫
  have val i (h : M.mem i n) : ∃ t, usedSchema.denote (usedEnv L p) i t := by
    obtain ⟨s,hs⟩ := (fp.domain i).mp h
    obtain ⟨t,st⟩ := row_exists C d fp (iw i h) hs
    exact ⟨t,(readUsed C L p i t).mpr ⟨s,hs,st⟩⟩
  have fT : Finite_d I w T := by
    refine ZF.finite_defined_image_l I Z hw
      ⟨n,nw,ZF.exists_inclusionInjection Z I (fun _ (h : M.mem _ n) => h)⟩
      usedSchema (usedEnv L p) val (fun i h t v ut uv => used_unique C d fp (iw i h)
        ((readUsed C L p i t).mp ut) ((readUsed C L p i v).mp uv)) ?_
    intro t
    constructor
    · intro ht
      obtain ⟨_,i,hin,ut⟩ := (read t).mp ht
      exact ⟨i,hin,(readUsed C L p i t).mpr ut⟩
    · rintro ⟨i,hin,h⟩
      have ut := (readUsed C L p i t).mp h
      exact (read t).mpr ⟨row_in_levy C d hi (iw i hin) ut.choose_spec.2,i,hin,ut⟩
  obtainₛ y,uy := ⟪⋃T⟫
  refine ⟨y,ZF.finite_union_family_l I Z hw fT
    (fun t ht => ((hi.conditions t).mp ((read t).mp ht).1).1.2) uy,?_⟩
  intro v
  constructor
  · intro vy
    obtain ⟨t,ht,vt⟩ := (uy v).mp vy
    obtain ⟨_,i,_,s,ips,st⟩ := (read t).mp ht
    exact ⟨i,s,t,ips,st,vt⟩
  · rintro ⟨i,s,t,ips,st,vt⟩
    have hin := (fp.domain i).mpr ⟨s,ips⟩
    exact (uy v).mpr ⟨t,(read t).mpr ⟨row_in_levy C d hi (iw i hin) st,i,hin,s,ips,st⟩,vt⟩

include d hi graph in
/-- The condition map is total. Uniqueness of a block at a given cell
is proved from its address in the ordinary collapse. -/
theorem fold_total {p : M.Domain} (prod : Fp_product_d Z w A P R) (pp : M.mem p P) :
    ∃ y, Entry_d M p y F := by
  obtain ⟨n,nw,fp⟩ := (prod.conditions p).mp pp
  obtain ⟨y,fin,fold⟩ := finite_fold C d hi fp nw
  have hw := d.ladder.omega
  have b := fold_blocks C d graph
  have iw {i s} (is' : Entry_d M i s p) :=
    (hw.isOrdinal (ZF.modelsKP Z)).transitive n nw i ((fp.domain i).mpr ⟨s,is'⟩)
  have lift {v} (vy : M.mem v y) : ∃ t, M.mem t Q ∧ M.mem v t := by
    obtain ⟨_,_,t,ips,st,vt⟩ := (fold v).mp vy
    exact ⟨t,row_in_levy C d hi (iw ips) st,vt⟩
  refine ⟨y,(graph p y).mpr ⟨pp,(hi.conditions y).mpr ⟨⟨⟨⟨?_,?_⟩,?_⟩,fin⟩,?_⟩,fold⟩⟩
  · intro v vy
    obtain ⟨t,tq,vt⟩ := lift vy
    exact ((hi.conditions t).mp tq).1.1.1.1 v vt
  · rintro x a c ⟨v,cv,vy⟩ ⟨r,cr,ry⟩
    obtain ⟨i,s,t,ips,st,vt⟩ := (fold v).mp vy
    obtain ⟨j,u,z,jpu,uz,rz⟩ := (fold r).mp ry
    have ti := row_in_levy C d hi (iw ips) st
    have kv := (prep_kpair_iff_l Z.1 I _ _ _).mp cv
    have kr := (prep_kpair_iff_l Z.1 I _ _ _).mp cr
    obtain ⟨γ,_,k,_,cx,_⟩ := ((hi.conditions t).mp ti).2 x a ⟨v,kv,vt⟩
    have same (m) (mw : M.mem m w) := (block_address C hw b mw (iw ips) st cx kv vt).symm.trans
      (block_address C hw b mw (iw jpu) uz cx kr rz)
    have ij : i = j := by
      rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 (iw ips) (iw jpu) with eq|lt|gt
      · exact eq
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j ((same j (iw jpu)).mp lt)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((same i (iw ips)).mpr gt)).elim
    subst j
    have eq : t = z := used_unique C d fp (iw ips) ⟨s,ips,st⟩ ⟨u,jpu,uz⟩
    subst z
    exact ((hi.conditions t).mp ti).1.1.1.2 x a c ⟨v,cv,vt⟩ ⟨r,cr,rz⟩
  · rintro x a ⟨v,cv,vy⟩
    obtain ⟨t,tq,vt⟩ := lift vy
    exact ((hi.conditions t).mp tq).1.1.2 x a ⟨v,cv,vt⟩
  · rintro x a ⟨v,cv,vy⟩
    obtain ⟨t,tq,vt⟩ := lift vy
    exact ((hi.conditions t).mp tq).2 x a ⟨v,cv,vt⟩

include d graph in
theorem fold_mono (prod : Fp_product_d Z w A P R)
    {p q y z : M.Domain} (py : Entry_d M p y F) (qz : Entry_d M q z F)
    (pq : Entry_d M p q R) : M.MemberSubset z y := by
  obtain ⟨_,_,fold⟩ := (graph p y).mp py
  obtain ⟨qp,_,fold'⟩ := (graph q z).mp qz
  obtain ⟨n,nw,fp⟩ := (prod.conditions p).mp ((graph p y).mp py).1
  intro v vz
  obtain ⟨i,s,t,iqs,st,vt⟩ := (fold' v).mp vz
  obtain ⟨u,ipu,su⟩ := ((prod.order p q).mp pq).2.2 i s iqs
  have iw := (d.ladder.omega.isOrdinal (ZF.modelsKP Z)).transitive n nw i ((fp.domain i).mpr ⟨u,ipu⟩)
  obtain ⟨r,ur⟩ := row_exists C d fp iw ipu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,tail,_,ord,dense,rows⟩ := d.rows i iw
  have e := (rows u r).mp ur
  have h := (rows s t).mp st
  have rt := dense.mono u s r t e h ((ord u s).mpr
    ⟨(dense.domain u r e).1.1,(dense.domain s t h).1.1,su⟩)
  exact (fold v).mpr ⟨i,u,r,ipu,ur,((tail.order r t).mp rt).2.2 v vt⟩

#print axioms fold_total
#print axioms fold_mono
#print axioms fold_graph_exists
#print axioms fold_blocks

end UltimateL.Intro.WeakCollapse.ProductLevy

