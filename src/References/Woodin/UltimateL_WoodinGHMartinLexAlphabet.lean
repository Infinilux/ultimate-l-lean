import UltimateL_WoodinGHBlockOrder
import UltimateL_WoodinGHPackedLetters
import UltimateL_WoodinGHPathPair
import UltimateL_WoodinGHKleeneBrouwer

/-! The Martin--Steel bad-witness comparison reads the input move first,
and only then the ordinal coordinate. A mere injection small enough
for the projection theorem need not preserve that order. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ P Q : M.Domain} (real : Baire_d J w R)
    (th : Theta J R θ) (pt : M.mem P θ) (pair : M.IsCartesianProduct J Q w P)

/-- Law of the coding chart for a single true witness letter. -/
def GhMSLexChart (w P Q δ E : M.Domain) : Prop :=
  M.IsSetBijectionFromTo J E Q δ ∧ ∀ p q x a y b i j,
    M.mem x w → M.mem a P → M.mem y w → M.mem b P → J.Codes p x a → J.Codes q y b →
    Rd_entry_d p i E → Rd_entry_d q j E → (M.mem i j ↔ M.mem x y ∨ (x=y ∧ M.mem a b))

include real th pt pair in
set_option maxHeartbeats 1400000 in
theorem gh_martin_input_first_alphabet :
    ∃ δ E, M.mem δ θ ∧ GhMSLexChart Z w P Q δ E := by
  let ow := real.1.isOrdinal K
  let op := th.1.mem pt
  obtain ⟨R₀,_,ordRead,Rwo,_⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z J op
    (show M.MemberSubset P P from fun _ => id)
  obtainₛ C,prod := ⟪P × w⟫ using J
  obtain ⟨S,wo,lex⟩ := gh_block_order Z Rwo ow prod
  obtain ⟨δ,typ,_⟩ := ZF.wellOrderType_existsUnique Z J wo
  have od := typ.isOrdinal Z J wo
  obtain ⟨f,collapse,ran⟩ := typ
  have ff : M.IsSetFunctionFromTo J f C δ :=
    ⟨collapse.1,collapse.2.1,fun c cc => ((collapse.2.1 c).mp cc).imp
      fun i ci => ⟨(ran i).mpr ⟨c,ci⟩,ci⟩⟩
  obtainₛ (point) E,ef,read := ⟪p ∈ Q ↦ i ∈ δ | ∃ x a c, kpair0_sat_l(p,x,a) ∧
    kpair0_sat_l(c,a,x) ∧ rd_entry0_sat_l(c,i,f)⟫ using J
  case value =>
    intro p pq
    obtain ⟨x,xw,a,ap,pxa⟩ := (pair p).mp pq
    obtain ⟨c,cax⟩ := J.total a x
    obtain ⟨i,id',ci⟩ := ff.2.2 c ((prod c).mpr ⟨a,ap,x,xw,cax⟩)
    refine ⟨i,id',⟨x,a,c,pxa,cax,ci⟩,?_⟩
    rintro j ⟨y,b,d,pyb,dby,dj⟩
    obtain ⟨rfl,rfl⟩ := J.injective pxa pyb
    obtain rfl := J.unique cax dby
    exact ff.1.2 _ _ _ ci dj
  have onto : M.IsSetSurjectiveOnto J E Q δ := by
    intro i id'
    obtain ⟨c,ci⟩ := (ran i).mp id'
    obtain ⟨a,ap,x,xw,cax⟩ := (prod c).mp (ff.input_mem_of_pairMember ci)
    obtain ⟨p,pxa⟩ := J.total x a
    have pq := (pair p).mpr ⟨x,xw,a,ap,pxa⟩
    exact ⟨p,pq,(read p i).mpr ⟨pq,x,a,c,pxa,cax,ci⟩⟩
  have inj : M.IsSetInjectionFromTo J E Q δ := by
    refine ⟨ef,?_⟩
    intro p q i pi qi
    obtain ⟨_,x,a,c,pxa,cax,ci⟩ := (read p i).mp pi
    obtain ⟨_,y,b,d,qyb,dby,di⟩ := (read q i).mp qi
    obtain rfl := collapse.isSetInjective Z J wo _ _ _ ci di
    obtain ⟨rfl,rfl⟩ := J.injective cax dby
    exact J.unique pxa qyb
  obtain ⟨γ,j,gt,_,small⟩ := gh_packed_letters Z pair real th pt
  obtain ⟨μ,g,om,_,gm,gf,gs⟩ := gh_seed_norm Z real th gt
  have dt : M.mem δ θ := by
    apply Classical.byContradiction
    intro no
    have td : M.MemberSubset θ δ := by
      rcases KP.ordinal_trichotomy_l K th.1 od with eq|lt|lt
      · exact eq ▸ fun _ => id
      · exact od.transitive.memberSubset lt
      · exact (no lt).elim
    obtainₛ V,un := ⟪R ∪ θ⟫
    obtainₛ H,_rel,rd := ⟪r,i ∈ V | ∃ p c, rd_entry0_sat_l(r,c,g) ∧
      rd_entry0_sat_l(p,c,j) ∧ rd_entry0_sat_l(p,i,E)⟫ using J
    apply gh_no_real_hit Z (D:=H) th
    · intro i it
      obtain ⟨p,pq,pi⟩ := onto i (td i it)
      obtain ⟨c,cg,pc⟩ := small.1.2.2 p pq
      have cm : M.mem c μ := gm.elim (fun eq => eq ▸ cg) (fun gμ => om.transitive γ gμ c cg)
      obtain ⟨r,rr,rc⟩ := gs c cm
      exact ⟨r,rr,(rd r i).mpr ⟨(un r).mpr (.inl rr),(un i).mpr (.inr it),p,c,rc,pc,pi⟩⟩
    · intro r i l ri rl
      obtain ⟨_,_,p,c,rc,pc,pi⟩ := (rd r i).mp ri
      obtain ⟨_,_,q,d,rd',qd,ql⟩ := (rd r l).mp rl
      obtain rfl := gf.1.2 _ _ _ rc rd'
      obtain rfl := small.2 _ _ _ pc qd
      exact ef.1.2 _ _ _ pi ql
  refine ⟨δ,E,dt,⟨inj,onto⟩,?_⟩
  intro p q x a y b i l xw ap yw bp pxa qyb pi ql
  obtain ⟨_,x',a',c,pa,cax,ci⟩ := (read p i).mp pi
  obtain ⟨_,y',b',d,qb,dby,dl⟩ := (read q l).mp ql
  obtain ⟨rfl,rfl⟩ := J.injective pxa pa
  obtain ⟨rfl,rfl⟩ := J.injective qyb qb
  refine (collapse.relation_iff_mem Z J wo ci dl).symm.trans
    ((lex c d a b x y ap bp xw yw cax dby).trans ?_)
  exact or_congr Iff.rfl (and_congr Iff.rfl ((ordRead a b).trans ⟨fun h => h.2.2,fun h => ⟨ap,bp,h⟩⟩))


/-- Literal lexicographic comparison of the two partial, potentially
different-length words: unlike Kleene--Brouwer this requires an
actual letter from BOTH words at the first strict disagreement. -/
def GhMSWordStrict (w s t : M.Domain) : Prop :=
  ∃ i, M.mem i w ∧ GhAgree i s t ∧ ∃ c d, Rd_entry_d i c s ∧ Rd_entry_d i d t ∧ M.mem c d

def GhMSPairStrict (w x f y g : M.Domain) : Prop :=
  ∃ i, M.mem i w ∧ GhAgree i x y ∧ GhAgree i f g ∧ ∃ u a v b,
    Rd_entry_d i u x ∧ Rd_entry_d i a f ∧ Rd_entry_d i v y ∧ Rd_entry_d i b g ∧
    (M.mem u v ∨ (u=v ∧ M.mem a b))

variable {δ E m n s t x f y g h h' : M.Domain}
    (chart : GhMSLexChart Z w P Q δ E)
    (xf : Fn0_d m w x) (ff : Fn0_d m P f) (hf : Fn0_d m Q h)
    (yf : Fn0_d n w y) (gf : Fn0_d n P g) (h'f : Fn0_d n Q h')
    (zip : Td_zip_d x f h) (zip' : Td_zip_d y g h')
    (rec : Fseq_recode_d J E h s) (rec' : Fseq_recode_d J E h' t)

include Z chart hf h'f rec rec' in
private theorem ms_packed_agree {i : M.Domain} : GhAgree i s t ↔ GhAgree i h h' := by
  constructor
  · intro near j ji p
    have move {l r r' b b' : M.Domain} (bf : Fn0_d l Q b)
        (rc : Fseq_recode_d J E b r) (rc' : Fseq_recode_d J E b' r')
        (law : ∀ a, Rd_entry_d j a r → Rd_entry_d j a r') (jp : Rd_entry_d j p b) :
        Rd_entry_d j p b' := by
      obtain ⟨a,_,pa⟩ := chart.1.1.1.2.2 p (bf.bound_l jp).2
      obtain ⟨q,jq,qa⟩ := (rc'.2 j a).mp (law a ((rc.2 j a).mpr ⟨p,jp,pa⟩))
      exact chart.1.1.2 _ _ _ qa pa ▸ jq
    exact ⟨move hf rec rec' (fun a => (near j ji a).mp),move h'f rec' rec (fun a => (near j ji a).mpr)⟩
  · intro near j ji a
    refine (rec.2 j a).trans ((Iff.trans ?_ (rec'.2 j a).symm))
    exact exists_congr fun q => and_congr (near j ji q) Iff.rfl

include Z chart xf ff hf yf gf h'f zip zip' rec rec' in
theorem gh_martin_packed_prefix_agree {i : M.Domain} :
    GhAgree i s t ↔ GhAgree i x y ∧ GhAgree i f g := by
  have a := ms_packed_agree Z chart hf h'f rec rec' (i:=i)
  refine a.trans ⟨?_,?_⟩
  · intro near
    have one : GhAgree i x y := by
      intro j ji u
      refine ((gh_path_left Z xf ff zip).2 j u).trans (Iff.trans ?_ ((gh_path_left Z yf gf zip').2 j u).symm)
      exact exists_congr fun p => exists_congr fun _ => and_congr (near j ji p) Iff.rfl
    refine ⟨one,?_⟩
    intro j ji b
    refine ((gh_path_right Z xf ff zip).2 j b).trans (Iff.trans ?_ ((gh_path_right Z yf gf zip').2 j b).symm)
    exact exists_congr fun p => exists_congr fun _ => and_congr (near j ji p) Iff.rfl
  · rintro ⟨nr,ns⟩ j ji p
    refine (zip j p).trans (Iff.trans ?_ (zip' j p).symm)
    exact exists_congr fun u => exists_congr fun b => and_congr (nr j ji u) (and_congr (ns j ji b) Iff.rfl)

include Z chart xf ff hf yf gf h'f zip zip' rec rec' in
theorem gh_martin_exact_word_comparison :
    GhMSWordStrict (M:=M) w s t ↔ GhMSPairStrict (M:=M) w x f y g := by
  have pre := fun {i} => gh_martin_packed_prefix_agree Z chart xf ff hf yf gf h'f zip zip' rec rec' (i:=i)
  constructor
  · rintro ⟨i,iw,agree,c,d,ic,id',lt⟩
    obtain ⟨p,ip,pc⟩ := (rec.2 i c).mp ic
    obtain ⟨q,iq,qd⟩ := (rec'.2 i d).mp id'
    obtain ⟨u,a,iu,ia,pu⟩ := (zip i p).mp ip
    obtain ⟨v,b,iv,ib,qv⟩ := (zip' i q).mp iq
    exact ⟨i,iw,(pre.mp agree).1,(pre.mp agree).2,u,a,v,b,iu,ia,iv,ib,
      (chart.2 p q u a v b c d (xf.bound_l iu).2 (ff.bound_l ia).2 (yf.bound_l iv).2
        (gf.bound_l ib).2 pu qv pc qd).mp lt⟩
  · rintro ⟨i,iw,ag,ah,u,a,v,b,iu,ia,iv,ib,lt⟩
    obtain ⟨p,pu⟩ := J.total u a
    obtain ⟨q,qv⟩ := J.total v b
    have ip := (zip i p).mpr ⟨u,a,iu,ia,pu⟩
    have iq := (zip' i q).mpr ⟨v,b,iv,ib,qv⟩
    obtain ⟨c,_,pc⟩ := chart.1.1.1.2.2 p (hf.bound_l ip).2
    obtain ⟨d,_,qd⟩ := chart.1.1.1.2.2 q (h'f.bound_l iq).2
    exact ⟨i,iw,pre.mpr ⟨ag,ah⟩,c,d,(rec.2 i c).mpr ⟨p,ip,pc⟩,(rec'.2 i d).mpr ⟨q,iq,qd⟩,
      (chart.2 p q u a v b c d (xf.bound_l iu).2 (ff.bound_l ia).2 (yf.bound_l iv).2
        (gf.bound_l ib).2 pu qv pc qd).mpr lt⟩

#print axioms gh_martin_input_first_alphabet
#print axioms gh_martin_packed_prefix_agree
#print axioms gh_martin_exact_word_comparison
end UltimateL.Intro.RankMarker
