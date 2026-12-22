import UltimateL_FilterCode

/-!
# Choosing a path along the model's own ω

A run follows successive positions (i,(j,h)), where j is the digit at i
of the desired real and h decides the relevant open sets. Dependent
choice in the model gives a run. Both the position clock and refinement
between non-adjacent letters are proved by *internal* induction.
-/
namespace UltimateL.Sealing.FMW
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro
universe u v
variable {M : Structure.{u}} {w R A H L N X τ f : M.Domain}


variable {V Y F G T r q : M.Domain}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Position / position_m (w Y V r G z) in M :=
  ⟪∃ i ∈ w, ∃ y ∈ Y, ∃ j, ∃ h ∈ V, kpair0_sat_l(z,i,y) ∧ kpair0_sat_l(y,j,h) ∧
    rd_entry0_sat_l(i,j,r) ∧ rd_entry0_sat_l(i,y,G)⟫

set_predicate Next / next_m (L z t) in M using Z.1, Z :=
  ⟪∃ i y j h k u d b, kpair0_sat_l(z,i,y) ∧ kpair0_sat_l(y,j,h) ∧
    kpair0_sat_l(t,k,u) ∧ kpair0_sat_l(u,d,b) ∧
    Formula.satisfies_isSuccessor_iff(k,i) ∧ rd_entry0_sat_l(b,h,L)⟫

/-- A starting cone and a further correct decision below each of its members. -/
def Ready (w L Y V r G : M.Domain) : Prop :=
  (∃ a, M.mem a V) ∧
    ∀ i, M.mem i w → ∀ a, M.mem a V →
      ∃ y, M.mem y Y ∧ ∃ j b, M.mem b V ∧ KPair_d M y j b ∧
        Rd_entry_d (M := M) i j r ∧ Rd_entry_d (M := M) i y G ∧ Rd_entry_d (M := M) b a L

variable (hw : M.IsOmega w)
include hw

include Z in
theorem choose_positions (C : M.Models ZFC) (ready : Ready (M := M) w L Y V r G) :
    ∃ D c, (∀ z, M.mem z D ↔ Position (M := M) w Y V r G z) ∧
      M.IsSetFunctionFromTo I c w D ∧
      (∀ i z, Rd_entry_d (M := M) i z c → ∃ y, KPair_d M z i y) ∧
      ∀ i k z t, M.SuccessorOf k i → Rd_entry_d (M := M) i z c →
        Rd_entry_d (M := M) k t c → Next (M := M) L z t := by
  obtain ⟨W,hW⟩ := ZF.exists_cartesianProduct Z I w Y
  obtainₛ D,hD := ⟪z ∈ W | Position(w,Y,V,r,G,z)⟫
  obtainₛ B,_rel,hB := ⟪z,t ∈ D | Next(L,z,t)⟫ using (I)
  have valid (z) : M.mem z D ↔ Position (M := M) w Y V r G z := by
    refine (hD z).trans ⟨And.right,fun a => ⟨?_,a⟩⟩
    obtain ⟨i,hi,y,hy,_,_,_,code,_⟩ := a
    exact (hW z).mpr ⟨i,hi,y,hy,code⟩
  obtain ⟨e,he,ew⟩ := hw.1.1
  obtain ⟨a,ha⟩ := ready.1
  obtain ⟨y,hy,j,b,hb,k,ej,ey,_⟩ := ready.2 e ew a ha
  obtain ⟨z,zy⟩ := I.total e y
  have h0 := (valid z).mpr ⟨e,ew,y,hy,j,b,hb,zy,k,ej,ey⟩
  have serial (s) (hs : M.mem s D) : ∃ t, M.mem t D ∧ M.PairMember I s t B := by
    obtain ⟨i,hi,y',_,j',h,hh,sy,yh,_⟩ := (valid s).mp hs
    obtain ⟨n,succ,hn⟩ := hw.1.2 i hi
    obtain ⟨u,hu,d,m,hm,um,nd,nu,mh⟩ := ready.2 n hn h hh
    obtain ⟨t,tu⟩ := I.total n u
    have ht := (valid t).mpr ⟨n,hn,u,hu,d,m,hm,tu,um,nd,nu⟩
    exact ⟨t,ht,(hB s t).mpr ⟨hs,ht,i,y',j',h,n,u,d,m,sy,yh,tu,um,succ,mh⟩⟩
  obtain ⟨c,fn,start,step⟩ := ZFC.dependent_choice_l I C hw h0 serial
  have next i n s t (sn : M.SuccessorOf n i) (is' : M.PairMember I i s c)
      (nt : M.PairMember I n t c) := ((hB s t).mp (step i n s t sn is' nt)).2.2
  have clock : ∀ i, M.mem i w → ∀ s, Rd_entry_d (M := M) i s c → ∃ u, KPair_d M s i u := by
    apply hw.induction (fun i => ∀ s, Rd_entry_d (M := M) i s c → ∃ u, KPair_d M s i u)
    · obtainₛ A',hA := ⟪i ∈ w | ∀ s, rd_entry0_sat_l(i,s,c) → ∃ u, kpair0_sat_l(s,i,u)⟫
      exact ⟨A',hA⟩
    · intro o ho s os
      have eq : o = e := Z.1.eq_of_same_members _ _ (fun t => iff_of_false (ho t) (he t))
      subst o
      have := fn.1.2 _ _ _ os (start e he)
      subst s
      exact ⟨y,zy⟩
    · intro i hi ih n sn t nt
      obtain ⟨s,_,is'⟩ := fn.2.2 i hi
      obtain ⟨u,su⟩ := ih s is'
      obtain ⟨i',y',_,_,k',u',_,_,sy,_,tu,_,kn,_⟩ := next i n s t sn is' nt
      obtain ⟨rfl,rfl⟩ := I.injective su sy
      exact ⟨u',sn.eq Z.1 kn ▸ tu⟩
  exact ⟨D,c,valid,fn,fun i s e' => clock i (fn.input_mem_of_pairMember e') s e',next⟩

def Adjacent (L q : M.Domain) : Prop :=
  ∀ i k y z j h b a, M.SuccessorOf k i → Rd_entry_d (M := M) i y q →
    Rd_entry_d (M := M) k z q → KPair_d M y j h → KPair_d M z b a →
    Rd_entry_d (M := M) a h L

theorem choose_letters (C : M.Models ZFC) (ready : Ready (M := M) w L Y V r G)
    (fr : M.IsSetFunctionFromTo I r w w) :
    ∃ q, M.IsSetFunctionFromTo I q w Y ∧ M.IsLeftFunctionProjection I r q w w ∧
      (∀ i y, Rd_entry_d (M := M) i y q → Rd_entry_d (M := M) i y G) ∧
        Adjacent (M := M) L q := by
  obtain ⟨D,c,valid,fn,clock,next⟩ := choose_positions Z hw C ready
  obtainₛ (point) q,fq,read := ⟪i ∈ w ↦ y ∈ Y |
    ∃ s, rd_entry0_sat_l(i,s,c) ∧ kpair0_sat_l(s,i,y)⟫ using (I)
  case value =>
    intro i hi
    obtain ⟨s,hs,edge⟩ := fn.2.2 i hi
    obtain ⟨y,sy⟩ := clock i s edge
    obtain ⟨_,_,_,hy,_,_,_,pair,_⟩ := (valid s).mp hs
    obtain ⟨rfl,rfl⟩ := I.injective sy pair
    refine ⟨y,hy,⟨s,edge,sy⟩,?_⟩
    rintro z ⟨t,it,ty⟩
    have := fn.1.2 _ _ _ edge it
    subst t
    exact (I.injective sy ty).2
  have letter {i y} (iy : M.PairMember I i y q) :
      ∃ j h, KPair_d M y j h ∧ M.PairMember I i j r ∧ M.PairMember I i y G := by
    obtain ⟨_,s,edge,sy⟩ := (read i y).mp iy
    obtain ⟨_,_,_,_,j,h,_,pair,yh,ij,ig⟩ := (valid s).mp (fn.output_mem_of_pairMember edge)
    obtain ⟨rfl,rfl⟩ := I.injective sy pair
    exact ⟨j,h,yh,ij,ig⟩
  refine ⟨q,fq,⟨fr,?_⟩,?_,?_⟩
  · intro i j
    constructor
    · intro ij
      obtain ⟨y,_,iy⟩ := fq.2.2 i (fr.input_mem_of_pairMember ij)
      obtain ⟨b,h,k,ib,_⟩ := letter iy
      exact ⟨y,h,iy,fr.1.2 _ _ _ ib ij ▸ k⟩
    · rintro ⟨y,h,iy,k⟩
      obtain ⟨b,_,k',ib,_⟩ := letter iy
      exact (I.injective k' k).1 ▸ ib
  · intro i y iy
    obtain ⟨_,_,_,_,ig⟩ := letter iy
    exact ig
  · intro i n y z j h b a sn iy nz yh za
    obtain ⟨_,s,edge,sy⟩ := (read i y).mp iy
    obtain ⟨_,t,edge',tz⟩ := (read n z).mp nz
    obtain ⟨_,_,_,_,_,_,_,_,sy',yh',tz',za',_,ah⟩ := next i n s t sn edge edge'
    obtain ⟨rfl,rfl⟩ := I.injective sy sy'
    obtain ⟨rfl,rfl⟩ := I.injective tz tz'
    obtain ⟨rfl,rfl⟩ := I.injective yh yh'
    obtain ⟨rfl,rfl⟩ := I.injective za za'
    exact ah

/-- Local refinement implies refinement between every ordered pair
of positions in this model, including its nonstandard finite indices. -/
theorem to_track (l : Refines (M := M) H L) (alphabet : M.IsCartesianProduct I Y w H)
    (fq : M.IsSetFunctionFromTo I q w Y)
    (read : ∀ i y, Rd_entry_d (M := M) i y q → Rd_entry_d (M := M) i y G)
    (step : Adjacent (M := M) L q) : Track (M := M) L G q := by
  let All (k : M.Domain) := ∀ i y z j h b a, M.mem i k → Rd_entry_d (M := M) i y q →
    Rd_entry_d (M := M) k z q → KPair_d M y j h → KPair_d M z b a → Rd_entry_d (M := M) a h L
  have lower : ∀ k, M.mem k w → All k := by
    apply hw.induction All
    · obtainₛ A',hA := ⟪k ∈ w | ∀ i y z j h b a, i ∈ k → rd_entry0_sat_l(i,y,q) →
        rd_entry0_sat_l(k,z,q) → kpair0_sat_l(y,j,h) → kpair0_sat_l(z,b,a) →
          rd_entry0_sat_l(a,h,L)⟫
      exact ⟨A',hA⟩
    · exact fun o ho i _ _ _ _ _ _ io => (ho i io).elim
    · intro n hn ih k sn i y z j h b a lt iy kz yh za
      rcases (sn i).mp lt with ni | eq
      · obtain ⟨v,hv,nv⟩ := fq.2.2 n hn
        obtain ⟨j',_,h',_,vh⟩ := (alphabet v).mp hv
        exact l.trans (step n k v z j' h' b a sn nv kz vh za) (ih i y v j h j' h' ni iy nv yh vh)
      · have : i = n := Z.1.eq_of_same_members _ _ eq
        subst i
        exact step _ _ _ _ _ _ _ _ sn iy kz yh za
  exact ⟨read,fun i k y z j h b a lt iy kz =>
    lower k (fq.input_mem_of_pairMember kz) i y z j h b a lt iy kz⟩

theorem path_exists (C : M.Models ZFC) (l : Refines (M := M) H L)
    (alphabet : M.IsCartesianProduct I Y w H)
    (fr : M.IsSetFunctionFromTo I r w w) (ready : Ready (M := M) w L Y V r G) :
    ∃ q, M.IsSetFunctionFromTo I q w Y ∧ M.IsLeftFunctionProjection I r q w w ∧
      Track (M := M) L G q := by
  obtain ⟨q,fq,pr,read,adj⟩ := choose_letters Z hw C ready fr
  exact ⟨q,fq,pr,to_track Z hw l alphabet fq read adj⟩

end UltimateL.Sealing.FMW
