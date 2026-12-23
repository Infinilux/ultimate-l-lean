import UltimateL_WoodinGHMartinLexAlphabet
import UltimateL_WoodinGHMartinBallotTower

/-! Martin--Steel's dom(ρ*) on the ordered ordinal alphabet of the
counterexample tree. Decode the *input* digit of each true witness
letter. At stage k take the downward closure of the first k numbered
input words. Exhaustion and closure no longer have to be supplied.
With the paper's prefix-monotone numbering, this is exactly the test
“the number of this input word belongs to k”. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMSInputWord / ghMSInputWord_m (p r x) in M :=
  ⟪∀ i d, rd_entry0_sat_l(i,d,x) ↔ ∃ a, rd_entry0_sat_l(i,a,r) ∧ rd_entry0_sat_l(a,d,p)⟫
set_predicate GhMSDomain / ghMSDomain_m (I e k x) in M :=
  ⟪∃ t ∈ I, ∃ j ∈ k, x ⊆ t ∧ rd_entry0_sat_l(t,j,e)⟫

variable {w P Q δ E I F p G e : M.Domain}

theorem gh_martin_input_digit (pair : M.IsCartesianProduct J Q w P)
    (bij : M.IsSetBijectionFromTo J E Q δ) :
    ∃ p, Fn0_d δ w p ∧ ∀ a x, Rd_entry_d a x p ↔
      ∃ b t, M.mem x w ∧ M.mem b P ∧ J.Codes t x b ∧ Rd_entry_d t a E := by
  obtainₛ (point) p,pf,pr := ⟪a ∈ δ ↦ x ∈ w |
    ∃ b t, x ∈ w ∧ b ∈ P ∧ kpair0_sat_l(t,x,b) ∧ rd_entry0_sat_l(t,a,E)⟫ using J
  case value =>
    intro a ad
    obtain ⟨t,tq,ta⟩ := bij.2 a ad
    obtain ⟨x,xw,b,bp,tx⟩ := (pair t).mp tq
    refine ⟨x,xw,⟨b,t,xw,bp,tx,ta⟩,?_⟩
    rintro x' ⟨b',t',_,_,tx',ta'⟩
    obtain rfl := bij.1.2 _ _ _ ta ta'
    exact (J.injective tx tx').1
  refine ⟨p,fn0_of_function_l K pf,fun a x => (pr a x).trans ⟨And.right,?_⟩⟩
  exact fun h => ⟨h.elim fun _ h => h.elim fun _ h => bij.1.1.output_mem_of_pairMember h.2.2.2,h⟩

include Z in
private theorem ms_project {n r : M.Domain} (pf : Fn0_d δ w p) (rf : Fn0_d n δ r) :
    ∃ x, Fn0_d n w x ∧ GhMSInputWord (M:=M) p r x := by
  obtain ⟨x,xf,law⟩ := ZF.exists_compositionFunction Z J (fn0_function_l K rf) (fn0_function_l K pf)
  exact ⟨x,fn0_of_function_l K xf,fun i d => (law i d).trans
    ⟨And.right,fun h => ⟨h.elim fun _ hh => (rf.bound_l hh.1).1,h⟩⟩⟩

include Z in
private theorem ms_project_eq {n r x y : M.Domain} (xf : Fn0_d n w x) (yf : Fn0_d n w y)
    (h : GhMSInputWord (M:=M) p r x) (k : GhMSInputWord (M:=M) p r y) : x=y :=
  (fn0_function_l K xf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K yf).1.1
    (fun i d => (h i d).trans (k i d).symm)

include Z in
private theorem ms_project_sub {i r t x y : M.Domain} (xf : Fn0_d i w x)
    (h : GhMSInputWord (M:=M) p r x) (k : GhMSInputWord (M:=M) p t y)
    (sub : M.MemberSubset r t) : M.MemberSubset x y := by
  intro b bx
  obtain ⟨l,_,d,_,bd⟩ := xf.1 b bx
  obtain ⟨a,⟨v,vc,vr⟩,ad⟩ := (h l d).mp ⟨b,bd,bx⟩
  obtain ⟨b',bc,by'⟩ := (k l d).mpr ⟨a,⟨v,vc,sub v vr⟩,ad⟩
  exact J.unique bc bd ▸ by'

structure GhMSDomainGate (w δ I e p G : M.Domain) : Prop where
  read : ∀ k i r x, M.mem k w → M.mem i w → Fn0_d i δ r → Fn0_d i w x →
    GhMSInputWord (M:=M) p r x → (Rd_entry_d k r G ↔ GhMSDomain (M:=M) I e k x)
  exhaust : ∀ i r, M.mem i w → Fn0_d i δ r →
    ∃ t, M.mem t w ∧ ∀ k, M.mem k w → M.MemberSubset t k → Rd_entry_d k r G
  down : ∀ k i j r u, M.mem k w → M.mem i w → M.mem j w → Fn0_d i δ r →
    Fn0_d j δ u → M.MemberSubset u r → Rd_entry_d k r G → Rd_entry_d k u G

/-- An actual set relation on stages and finite witness words. Even
exhaustion and closure hold for any total finite-history numbering;
nothing here chooses all infinite paths or assumes closure of the dual tree. -/
theorem gh_martin_domain_gate (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (addr : M.IsSetFunctionFromTo J e I w) (pf : Fn0_d δ w p) :
    ∃ G, GhMSDomainGate (M:=M) w δ I e p G := by
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J Z hw δ
  obtainₛ W,un := ⟪w ∪ F⟫
  obtainₛ G,_rel,gr := ⟪k,r ∈ W | ∃ i ∈ w, ∃ x, Fn0_d(i,δ,r) ∧ Fn0_d(i,w,x) ∧
    GhMSInputWord(p,r,x) ∧ GhMSDomain(I,e,k,x)⟫ using J
  have read k i r x (kw : M.mem k w) (iw : M.mem i w) (rf : Fn0_d i δ r) (xf : Fn0_d i w x)
      (law : GhMSInputWord (M:=M) p r x) : Rd_entry_d k r G ↔ GhMSDomain (M:=M) I e k x := by
    refine ⟨fun kr => ?_,fun dom => (gr k r).mpr ⟨(un k).mpr (.inl kw),
      (un r).mpr (.inr ((fs r).mpr ⟨i,iw,fn0_function_l K rf⟩)),i,iw,x,rf,xf,law,dom⟩⟩
    obtain ⟨_,_,j,_,y,rj,yf,law',dom⟩ := (gr _ _).mp kr
    obtain rfl := rf.domain_eq_l Z.1 rj
    exact ms_project_eq Z yf xf law' law ▸ dom
  refine ⟨G,read,?_,?_⟩
  · intro i r iw rf
    obtain ⟨x,xf,law⟩ := ms_project Z pf rf
    have xI := (idx x).mpr ⟨i,iw,fn0_function_l K xf⟩
    obtain ⟨j,jw,xj⟩ := addr.2.2 x xI
    obtain ⟨t,tj,tw⟩ := hw.1.2 j jw
    exact ⟨t,tw,fun k kw tk => (read k i r x kw iw rf xf law).mpr ⟨x,xI,j,tk j tj.predecessor_mem,fun _ => id,xj⟩⟩
  · intro k i j r u kw iw jw rf uf ur kg
    obtain ⟨x,xf,law⟩ := ms_project Z pf rf
    obtain ⟨y,yf,law'⟩ := ms_project Z pf uf
    obtain ⟨t,tI,b,bk,xt,tb⟩ := (read k i r x kw iw rf xf law).mp kg
    exact (read k j u y kw jw uf yf law').mpr ⟨t,tI,b,bk,fun d dy => xt d (ms_project_sub Z yf law' law ur d dy),tb⟩

/-- For the authors' prefix-respecting numbering the down-closure is
literal equality with dom(ρ*) at every stage, including stage zero. -/
theorem gh_martin_domain_number (hw : M.IsOmega w) (addr : M.IsSetFunctionFromTo J e I w)
    (mono : ∀ x t a b, M.MemberSubset x t → Rd_entry_d x a e → Rd_entry_d t b e →
      a=b ∨ M.mem a b)
    {x i k : M.Domain} (xi : Rd_entry_d x i e) (kw : M.mem k w) :
    GhMSDomain (M:=M) I e k x ↔ M.mem i k := by
  refine ⟨fun ⟨t,_,j,jk,xt,tj⟩ => ?_,fun h => ⟨x,addr.input_mem_of_pairMember xi,i,h,fun _ => id,xi⟩⟩
  rcases mono x t i j xt xi tj with eq|ij
  · exact eq.symm ▸ jk
  · exact ((hw.isOrdinal K).mem kw).transitive j jk i ij

/-- A true input exits at exactly n when its length-n prefix is missing
and every shorter prefix is still inside the numbered neighbourhood. -/
set_predicate GhMSInputExit / ghMSInputExit_m (w I e k n x) in M :=
  ⟪(∀ t, Fn0_d(n,w,t) → t ⊆ x → ¬ GhMSDomain(I,e,k,t)) ∧
    ∀ j ∈ n, ∀ t, Fn0_d(j,w,t) → t ⊆ x → GhMSDomain(I,e,k,t)⟫

include Z in
/-- The true exit used in the bad-vs-bad payoff is the least missing
prefix of the INPUT coordinate alone, not of the whole packed alphabet. -/
theorem gh_martin_cut_exact (hw : M.IsOmega w) (pf : Fn0_d δ w p)
    (gate : GhMSDomainGate (M:=M) w δ I e p G) {k n x y u : M.Domain}
    (kw : M.mem k w) (nw : M.mem n w) (yf : Fn0_d w δ y) (xf : Fn0_d w w x)
    (inp : GhMSInputWord (M:=M) p y x) (uf : Fn0_d n δ u) (uy : M.MemberSubset u y) :
    GhMSCut (M:=M) w δ G k y u ↔ GhMSInputExit (M:=M) w I e k n x := by
  have match_prefix {j r t : M.Domain} (jw : M.mem j w) (rf : Fn0_d j δ r) (ry : M.MemberSubset r y)
      (tf : Fn0_d j w t) (tx : M.MemberSubset t x) :
      Rd_entry_d k r G ↔ GhMSDomain (M:=M) I e k t := by
    obtain ⟨v,vf,iv⟩ := ms_project Z pf rf
    have vx := ms_project_sub Z vf iv inp ry
    have h := ((ds_restrict_iff_l J (fn0_function_l K vf) (fn0_function_l K xf).1).mpr vx).eq Z.1
      ((ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K xf).1).mpr tx)
    exact h ▸ gate.read k j r v kw jw rf vf iv
  constructor
  · rintro ⟨j,_,fj,_,outside,earlier⟩
    obtain rfl := uf.domain_eq_l Z.1 fj
    refine ⟨fun t tf tx hit => outside ((match_prefix nw uf uy tf tx).mpr hit),?_⟩
    intro i hin t tf tx
    have iw := (hw.isOrdinal K).transitive _ nw i hin
    obtain ⟨r,rf,rr,_⟩ := ds_prefix_l J Z hw (fn0_function_l K yf) iw
    have ry := (ds_restrict_iff_l J rf (fn0_function_l K yf).1).mp rr
    exact (match_prefix iw (fn0_of_function_l K rf) ry tf tx).mp
      (earlier i hin r ⟨fn0_of_function_l K rf,ry⟩)
  · rintro ⟨outside,early⟩
    obtain ⟨t,tf,tc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    have tx := (ds_restrict_iff_l J tf (fn0_function_l K xf).1).mp tc
    refine ⟨n,nw,uf,uy,fun hit => outside t (fn0_of_function_l K tf) tx
      ((match_prefix nw uf uy (fn0_of_function_l K tf) tx).mp hit),?_⟩
    rintro i hi r ⟨rf,ry⟩
    have iw := (hw.isOrdinal K).transitive n nw i hi
    obtain ⟨v,vf,vc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) iw
    have vx := (ds_restrict_iff_l J vf (fn0_function_l K xf).1).mp vc
    exact (match_prefix iw rf ry (fn0_of_function_l K vf) vx).mpr
      (early i hi v (fn0_of_function_l K vf) vx)

#print axioms gh_martin_cut_exact
#print axioms gh_martin_input_digit
#print axioms gh_martin_domain_gate
#print axioms gh_martin_domain_number
end UltimateL.Intro.RankMarker
