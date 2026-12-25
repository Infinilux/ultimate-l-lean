import UltimateL_Woodin44FusionStage
import YesMetaZFC.SetTheory.RelationChain

/-! A native ω-sequence of the actual finite fusion tables, constructed
by internal DC. No external iteration through standard natural
numbers is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCjState / ghCjState_m (w P V k) in M :=
  ⟪∃ n ∈ w, ∃ f ∈ V, kpair0_sat_l(k,n,f) ∧ GhCjStage(n,P,f)⟫

set_predicate GhCjEdge / ghCjEdge_m (P Q D E k l) in M :=
  ⟪∃ n m f g, kpair0_sat_l(k,n,f) ∧ kpair0_sat_l(l,m,g) ∧
    Formula.satisfies_isSuccessor_iff(m,n) ∧ GhCjStageStep(n,m,Q,D,E,f,g)⟫

structure GhCjMaster (w P Q D E u G : M.Domain) : Prop where
  fn : ∃ V, Fn0_d w V G
  stage : ∀ n f, Rd_entry_d n f G → GhCjStage n P f
  initial : ∀ o f s, (∀ v, ¬ M.mem v o) → Rd_entry_d o f G → M.MemberSubset s o →
    Rd_entry_d s u f
  adjacent : ∀ n m f g, M.SuccessorOf m n → Rd_entry_d n f G → Rd_entry_d m g G →
    GhCjStageStep n m Q D E f g

theorem gh_cj_master_exists {w P Q D E U u : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (uP : M.mem u P)
    (ord : Cond_order_d M P Q P) (prod : M.IsCartesianProduct J U P P)
    (sub : ∀ A, M.mem A D → M.MemberSubset A U)
    (dense : ∀ A, M.mem A D → GhCjPairDense (M:=M) P Q A)
    (inj : M.IsSetInjectionFromTo J E D w) :
    ∃ G, GhCjMaster (M:=M) w P Q D E u G := by
  obtainₛ X,x := ⟪𝒫(w)⟫
  obtainₛ Y,y := ⟪X × P⟫ using J
  obtainₛ V,v := ⟪𝒫(Y)⟫
  have bounded n f (nw : M.mem n w) (st : GhCjStage n P f) : M.mem f V := by
    obtain ⟨B,b,ff⟩ := st
    refine (v f).mpr (fun k kf => ?_)
    obtain ⟨s,sB,a,aP,pair⟩ := ff.1 k kf
    have sx := (x s).mpr (fun i si => (hw.isOrdinal K).transitive n nw i ((b s).mp sB i si))
    exact (y k).mpr ⟨s,sx,a,aP,pair⟩
  obtainₛ W,ww := ⟪w × V⟫ using J
  obtainₛ S,s := ⟪k ∈ W | GhCjState(w,P,V,k)⟫
  have state n f (nw : M.mem n w) (st : GhCjStage n P f) (k) (kp : KPair_d M k n f) :
      M.mem k S := by
    have fv := bounded n f nw st
    exact (s k).mpr ⟨(ww k).mpr ⟨n,nw,f,fv,kp⟩,n,nw,f,fv,kp,st⟩
  obtain ⟨o,oz,ow⟩ := hw.1.1
  obtainₛ B,b := ⟪𝒫(o)⟫
  obtainₛ f,ff,fread := ⟪B ↦ u⟫ using J via uP
  have init : GhCjStage o P f := ⟨B,b,fn0_of_function_l K ff⟩
  obtain ⟨k,kof⟩ := J.total o f
  have ks := state o f ow init k kof
  obtainₛ Ed,_ed,edge := ⟪a, b ∈ S | GhCjEdge(P,Q,D,E,a,b)⟫ using J
  have progress a (aS : M.mem a S) : ∃ b, M.mem b S ∧ Rd_entry_d a b Ed := by
    obtain ⟨_,n,nw,g,_,kng,stage⟩ := (s a).mp aS
    obtain ⟨m,mn,mw⟩ := hw.1.2 n nw
    obtain ⟨g',st',step⟩ := gh_cj_stage_extension Z hw mw ord prod sub dense inj stage
    obtain ⟨b,bmg⟩ := J.total m g'
    have bS := state m g' mw st' b bmg
    exact ⟨b,bS,(edge a b).mpr ⟨aS,bS,n,m,g,g',kng,bmg,mn,step⟩⟩
  obtain ⟨H,hf,first,next⟩ := dc S Ed k ks progress
  have coords : ∀ n, M.mem n w → ∀ t, Rd_entry_d n t H → ∃ g, KPair_d M t n g := by
    apply hw.induction (fun n => ∀ t, Rd_entry_d n t H → ∃ g, KPair_d M t n g)
    · obtainₛ A,a := ⟪n ∈ w | ∀ t, rd_entry0_sat_l(n,t,H) → ∃ g, kpair0_sat_l(t,n,g)⟫
      exact ⟨A,a⟩
    · intro l lz t lt
      have lo := Z.1.eq_of_same_members l o (fun a => iff_of_false (lz a) (oz a))
      have eq := hf.1.2 l t k lt (first l lz)
      exact ⟨f,eq.symm ▸ lo.symm ▸ kof⟩
    · intro n nw ih m mn t mt
      obtain ⟨a,_,na⟩ := hf.2.2 n nw
      obtain ⟨g,ang⟩ := ih a na
      obtain ⟨_,_,n',m',g',g'',ang',tmg'',mn',_⟩ := (edge a t).mp (next n m a t mn na mt)
      obtain ⟨rfl,rfl⟩ := J.injective ang ang'
      exact ⟨g'',mn.eq Z.1 mn' ▸ tmg''⟩
  obtainₛ (point) G,gf,read := ⟪n ∈ w ↦ g ∈ V |
    ∃ t, rd_entry0_sat_l(n,t,H) ∧ kpair0_sat_l(t,n,g)⟫ using J
  case value =>
    intro n nw
    obtain ⟨t,ts,nt⟩ := hf.2.2 n nw
    obtain ⟨g,tng⟩ := coords n nw t nt
    obtain ⟨_,n',_,g',gv,tng',_⟩ := (s t).mp ts
    obtain ⟨rfl,rfl⟩ := J.injective tng tng'
    refine ⟨g,gv,⟨t,nt,tng⟩,?_⟩
    rintro r ⟨t',nt',tnr⟩
    obtain rfl := hf.1.2 n t t' nt nt'
    exact (J.injective tng tnr).2
  refine ⟨G,⟨⟨V,fn0_of_function_l K gf⟩,?_,?_,?_⟩⟩
  · intro n g ng
    obtain ⟨_,t,nt,tng⟩ := (read n g).mp ng
    obtain ⟨_,n',_,g',_,tng',st⟩ := (s t).mp (hf.output_mem_of_pairMember nt)
    obtain ⟨rfl,rfl⟩ := J.injective tng tng'
    exact st
  · intro l g a lz lg al
    obtain ⟨_,t,lt,tlg⟩ := (read l g).mp lg
    have kl := first l lz
    obtain rfl := hf.1.2 l t k lt kl
    have lo := Z.1.eq_of_same_members l o (fun v => iff_of_false (lz v) (oz v))
    obtain ⟨_,rfl⟩ := J.injective tlg kof
    exact (fread a u).mpr ⟨(b a).mpr (lo ▸ al),rfl⟩
  · intro n m f g mn nf mg
    obtain ⟨_,t,nt,tnf⟩ := (read n f).mp nf
    obtain ⟨_,l,ml,lmg⟩ := (read m g).mp mg
    obtain ⟨_,_,n',m',f',g',tnf',lmg',_,step⟩ := (edge t l).mp (next n m t l mn nt ml)
    obtain ⟨rfl,rfl⟩ := J.injective tnf tnf'
    obtain ⟨rfl,rfl⟩ := J.injective lmg lmg'
    exact step

#print axioms gh_cj_master_exists
end UltimateL.Intro.RankMarker
