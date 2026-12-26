import UBStrongCodePruning
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1000000

set_predicate VpRankFunction / vpRankFunction_m (D V R p z f) in M :=
  ⟪Fn0_d(D,V,f) ∧ ∀ d ∈ D,∀ a,rd_entry0_sat_l(d,a,f) ↔
    VpHere(R,d,p,a) ∨ ((∀ b,¬ VpHere(R,d,p,b)) ∧ Formula.satisfies_extensionalEq_iff_eq(a,z))⟫

include Z in
theorem vp_rank_function_exists {D V R p z : M.Domain} (zv : M.mem z V)
    (bound : ∀ d a,M.mem d D → VpHere R d p a → M.mem a V)
    (single : ∀ d a b,M.mem d D → VpHere R d p a → VpHere R d p b → a=b) :
    ∃ f,VpRankFunction D V R p z f := by
  obtainₛ (point) f,fn,read := ⟪d ∈ D ↦ a ∈ V |
    VpHere(R,d,p,a) ∨ ((∀ b,¬ VpHere(R,d,p,b)) ∧ a=z)⟫ using J
  case value =>
    intro d dd
    by_cases yes : ∃ a,VpHere R d p a
    · obtain ⟨a,h⟩ := yes
      exact ⟨a,bound d a dd h,.inl h,fun b hb=>hb.elim (fun h'=>single d a b dd h h')
        (fun bad=>(bad.1 a h).elim)⟩
    · exact ⟨z,zv,.inr ⟨fun a h=>yes ⟨a,h⟩,rfl⟩,
        fun b hb=>hb.elim (fun h=>(yes ⟨b,h⟩).elim) (fun h=>h.2.symm)⟩
  refine ⟨f,fn0_of_function_l K fn,fun d dd a=>?_⟩
  exact (read d a).trans ⟨fun h=>h.2,fun h=>⟨dd,h⟩⟩

/-- A genuine section choosing the least blocking ordinal whenever
there is one, using the same cutoff as the local code. -/
theorem vp_block_section {D F V X B G p z : M.Domain}
    (secs : RelSectionSet D F V X) (ff : M.IsSetFunctionFromTo J F D G)
    (range : M.IsUnionOf V G)
    (ford : ∀ d a,Rd_entry_d d a F → M.IsOrdinal a)
    (zero : ∀ d a,Rd_entry_d d a F → M.mem z a) :
    ∃ s,M.mem s X ∧ ∀ d a i,Rd_entry_d d a F → Rd_entry_d d i s →
      (∃ j,M.mem j a ∧ VpHere B d p j) → VpHere B d p i := by
  obtainₛ (point) s,fn,read := ⟪d ∈ D ↦ i ∈ V |
    ∃ a,rd_entry0_sat_l(d,a,F) ∧ i ∈ a ∧
      ((VpHere(B,d,p,i) ∧ ∀ j ∈ i,¬ VpHere(B,d,p,j)) ∨
        ((∀ j ∈ a,¬ VpHere(B,d,p,j)) ∧ i=z))⟫ using J
  case value =>
    intro d dd
    obtain ⟨a,aG,da⟩ := ff.2.2 d dd
    obtainₛ H,law := ⟪i ∈ a | VpHere(B,d,p,i)⟫
    by_cases non : ∃ i,M.mem i H
    · obtain ⟨i,ih,min⟩ := KP.mem_minimal_exists_d K non
      have ia := ((law i).mp ih).1
      have h := ((law i).mp ih).2
      have least j (ji : M.mem j i) : ¬ VpHere B d p j := fun hj =>
        min j ((law j).mpr ⟨(ford d a da).transitive i ia j ji,hj⟩) ji
      refine ⟨i,(range i).mpr ⟨a,aG,ia⟩,⟨a,da,ia,.inl ⟨h,least⟩⟩,?_⟩
      rintro j ⟨a',da',ja',good⟩
      have eq := ff.1.2 d a' a da' da
      subst a'
      rcases good with ⟨hj,jleast⟩|⟨no,_⟩
      · rcases KP.ordinal_trichotomy_l K ((ford d a da).mem ia) ((ford d a da).mem ja') with eq|lt|gt
        · exact eq
        · exact (jleast i lt h).elim
        · exact (least j gt hj).elim
      · exact (no i ia h).elim
    · have za := zero d a da
      have no i ia : ¬ VpHere B d p i := fun h=>non ⟨i,(law i).mpr ⟨ia,h⟩⟩
      refine ⟨z,(range z).mpr ⟨a,aG,za⟩,⟨a,da,za,.inr ⟨no,rfl⟩⟩,?_⟩
      rintro j ⟨a',da',ja',good⟩
      have eq := ff.1.2 d a' a da' da
      subst a'
      exact good.elim (fun h=>(no j ja' h.1).elim) (fun h=>h.2.symm)
  have sx := (secs s).mpr ⟨fn0_of_function_l K fn,fun d a i da di=>by
    obtain ⟨_,a',da',ia,_⟩ := (read d i).mp di
    exact ff.1.2 d a' a da' da ▸ ia⟩
  refine ⟨s,sx,fun d a i da di h=>?_⟩
  obtain ⟨_,a',da',ia,good⟩ := (read d i).mp di
  have eq := ff.1.2 d a' a da' da
  subst a'
  exact good.elim And.left (fun no=>h.elim fun j hj=>(no.1 j hj.1 hj.2).elim)

 /-- The key abstract rank-descent contradiction, using the same
countably complete degree measure. P is the actual set of finite
global configurations together with representative functions.
R(d,p,a) is the least dead rank of the local evaluation of p;
B(d,p,i) gives its actual blocking labels. Extension asks only for
a finite global next configuration realizing the class of the
chosen blocking section. All objects and relations are actual sets. -/
theorem vp_strong_rank_contradiction {w D U F V X G P R B H z : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (secs : RelSectionSet D F V X) (ff : M.IsSetFunctionFromTo J F D G)
    (range : M.IsUnionOf V G)
    (ford : ∀ d a,Rd_entry_d d a F → M.IsOrdinal a)
    (zero : ∀ d a,Rd_entry_d d a F → M.mem z a)
    (oH : M.IsOrdinal H) (zH : M.mem z H)
    (non : ∃ p,M.mem p P)
    (rankBound : ∀ d p a,M.mem d D → M.mem p P → VpHere R d p a → M.mem a H)
    (rankSingle : ∀ d p a b,M.mem d D → M.mem p P → VpHere R d p a → VpHere R d p b → a=b)
    (blockers : ∀ p,M.mem p P → ∃ A,M.mem A U ∧
      ∀ d,M.mem d A → ∃ a i,Rd_entry_d d a F ∧ M.mem i a ∧ VpHere B d p i)
    (extend : ∀ p,M.mem p P → ∀ s,M.mem s X →
      ∃ p',M.mem p' P ∧ ∃ A,M.mem A U ∧
        ∀ d,M.mem d A → ∀ i,Rd_entry_d d i s → VpHere B d p i →
          ∃ a b,VpHere R d p a ∧ VpHere R d p' b ∧ M.mem b a) : False := by
  -- Keep the existing public parameter for compatibility.
  have _ := oH
  obtain ⟨Prod,prod⟩ := KP.kprod_exists_l K D H
  obtainₛ W,wr := ⟪f ∈ 𝒫(Prod) | ∃ p ∈ P,VpRankFunction(D,H,R,p,z,f)⟫
  have rf p (pp : M.mem p P) : ∃ f,M.mem f W ∧ VpRankFunction D H R p z f := by
    obtain ⟨f,h⟩ := vp_rank_function_exists Z zH
      (fun d a dd=>rankBound d p a dd pp) (fun d a b dd=>rankSingle d p a b dd pp)
    have prodsub : M.MemberSubset f Prod := fun q qf=>by
      obtain ⟨d,dd,a,aH,da⟩ := h.1.1 q qf
      exact (prod q).mpr ⟨d,dd,a,aH,da⟩
    exact ⟨f,(wr f).mpr ⟨prodsub,p,pp,h⟩,h⟩
  obtain ⟨P0,P0P⟩ := non
  obtain ⟨f0,f0W,_⟩ := rf P0 P0P
  -- A bounded ordinal section space for all of the actual rank functions.
  obtain ⟨G',same⟩ := KP.exists_pair K H H
  have HH : M.mem H G' := (same H).mpr (.inl rfl)
  obtain ⟨Kc,kfn,kr⟩ := fn0_constant_l K (A:=D) HH
  obtain ⟨X',sec'⟩ := relative_sections_exist Z D Kc H
  have subW f (fw : M.mem f W) : M.mem f X' := by
    obtain ⟨_,p,_,h⟩ := (wr f).mp fw
    exact (sec' f).mpr ⟨h.1,fun d a v da dv=>((kr d a).mp da).2.symm ▸ (h.1.bound_l dv).2⟩
  obtainₛ T,_rel,tr := ⟪f,g ∈ W | RelLt(U,g,f)⟫ using J
  have serial f (fw : M.mem f W) : ∃ g,M.mem g W ∧ Rd_entry_d f g T := by
    obtain ⟨_,p,pp,rank⟩ := (wr f).mp fw
    obtain ⟨s,sx,pick⟩ := vp_block_section Z secs ff range ford zero (p:=p) (B:=B)
    obtain ⟨q,qp,A,au,low⟩ := extend p pp s sx
    obtain ⟨C,cu,block⟩ := blockers p pp
    obtain ⟨D',du,da,dc'⟩ := ultra.1.2.2.2 A C au cu
    obtain ⟨g,gw,rank'⟩ := rf q qp
    have lt : RelLt U g f := by
      refine ⟨D',du,fun d dd=>?_⟩
      have dD := ultra.1.1 D' du d dd
      obtain ⟨a,i,da',ia,hi⟩ := block d (dc' d dd)
      obtain ⟨j,_,dj⟩ := (fn0_function_l K ((secs s).mp sx).1).2.2 d dD
      have hj := pick d a j da' dj ⟨i,ia,hi⟩
      obtain ⟨b,c,rb,rc,cb⟩ := low d (da d dd) j dj hj
      exact ⟨c,b,(rank'.2 d dD c).mpr (.inl rc),(rank.2 d dD b).mpr (.inl rb),cb⟩
    exact ⟨g,gw,(tr f g).mpr ⟨fw,gw,lt⟩⟩
  obtain ⟨seq,sf,_,chain⟩ := dc W T f0 f0W serial
  exact relative_no_descending Z hw ultra cc sec' subW sf
    (fun i j g h succ ig jh=>((tr g h).mp (chain i j g h succ ig jh)).2.2)

#print axioms vp_block_section
#print axioms vp_strong_rank_contradiction
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
