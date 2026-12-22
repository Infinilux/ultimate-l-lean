import UltimateL_SteelRelabel
import UltimateL_SteelRQProjection

/-! Transport a system along a separate embedding of the support at each
node. Both the embedding table and all rank witnesses are internal. -/

namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {w X Y p q Q G G' x : M.Domain}

include Z in
theorem push_large_image {μ ν i : M.Domain}
    (u : FilterZF.Maximal_d (ℳ := M) X μ)
    (fi : Fn0_d (M := M) X Y i) (push : Ed_push_d X Y μ i ν) :
    ∀ B, M.mem B μ → ∃ C, M.mem C ν ∧
      ∀ y, M.mem y C → ∃ a, M.mem a B ∧ Rd_entry_d (M := M) a y i := by
  intro B hb
  obtainₛ C,hc := ⟪y ∈ Y | ∃ a ∈ B, rd_entry0_sat_l(a,y,i)⟫
  obtain ⟨D,hd⟩ := ed_pull_l Z X i C
  refine ⟨C,(push C).mpr ⟨fun y hy => ((hc y).mp hy).1,D,?_,hd⟩,
    fun y hy => ((hc y).mp hy).2⟩
  apply u.1.2.2.1 B D hb _ (fun a ha => ((hd a).mp ha).1)
  intro a ha
  have ax := u.1.1 B hb a ha
  obtain ⟨y,hy,ay⟩ := fi.2.1 a ax
  exact (hd a).mpr ⟨ax,y,(hc y).mpr ⟨hy,a,ha,ay⟩,ay⟩

def Intertwines (p q i j : M.Domain) : Prop :=
  ∀ b a, Rd_entry_d (M := M) b a p → ∀ y z,
    Rd_entry_d (M := M) b y j → Rd_entry_d (M := M) a z i →
    Rd_entry_d (M := M) y z q

def SameRanks (i f g : M.Domain) : Prop :=
  ∀ a y, Rd_entry_d (M := M) a y i → ∀ v,
    Rd_entry_d (M := M) a v f ↔ Rd_entry_d (M := M) y v g

include Z in
theorem drops_iff_push {μ ν i j f h f' h' : M.Domain}
    (u : FilterZF.Maximal_d (ℳ := M) X μ)
    (fp : Fn0_d (M := M) X X p) (fq : Fn0_d (M := M) Y Y q)
    (fi : Fn0_d (M := M) X Y i) (fj : Fn0_d (M := M) X Y j)
    (comm : Intertwines (M := M) p q i j) (push : Ed_push_d X Y μ j ν)
    (left : SameRanks (M := M) i f f') (right : SameRanks (M := M) j h h') :
    Drops (M := M) μ p f h ↔ Drops (M := M) ν q f' h' := by
  constructor
  · rintro ⟨B,hb,drop⟩
    obtain ⟨C,hc,read⟩ := push_large_image Z u fj push B hb
    refine ⟨C,hc,fun y hy => ?_⟩
    obtain ⟨b,bB,by'⟩ := read y hy
    obtain ⟨a,r,s,ba,ar,bs,lt⟩ := drop b bB
    obtain ⟨z,_,az⟩ := fi.2.1 a (fp.bound_l ba).2
    exact ⟨z,r,s,comm b a ba y z by' az,(left a z az r).mp ar,(right b y by' s).mp bs,lt⟩
  · rintro ⟨C,hc,drop⟩
    obtain ⟨_,B,hb,read⟩ := (push C).mp hc
    refine ⟨B,hb,fun b h => ?_⟩
    obtain ⟨bx,y,yC,by'⟩ := (read b).mp h
    obtain ⟨z,r,s,yz,zr,ys,lt⟩ := drop y yC
    obtain ⟨a,ax,ba⟩ := fp.2.1 b bx
    obtain ⟨t,_,at'⟩ := fi.2.1 a ax
    obtain rfl := unique_edge fq yz (comm b a ba y t by' at')
    exact ⟨a,r,s,ba,(left a _ at' r).mpr zr,(right b y by' s).mpr ys,lt⟩

#print axioms drops_iff_push

variable {B C F H α : M.Domain}

include Z in
/-- Simultaneous composition in every row of two internal tables. -/
theorem compose_rank_tables
    (table : Fn0_d (M := M) w C H) (ranks : Fn0_d (M := M) w B F)
    (maps : ∀ n i, Rd_entry_d (M := M) n i H → Fn0_d (M := M) X Y i)
    (vals : ∀ n f, Rd_entry_d (M := M) n f F → Fn0_d (M := M) Y α f) :
    ∃ B' F', Fn0_d (M := M) w B' F' ∧
      (∀ n g, Rd_entry_d (M := M) n g F' → Fn0_d (M := M) X α g) ∧
      ∀ n i f g, Rd_entry_d (M := M) n i H → Rd_entry_d (M := M) n f F →
        Rd_entry_d (M := M) n g F' → SameRanks (M := M) i g f := by
  let K := ZF.modelsKP Z
  obtain ⟨B',pool⟩ := ZF.exists_functionSpace Z I X α
  obtainₛ (point) F',ff,law := ⟪n ∈ w ↦ g ∈ B' | ∃ i f,
    rd_entry0_sat_l(n,i,H) ∧ rd_entry0_sat_l(n,f,F) ∧ fn0_sat_l(X,α,g) ∧
    ∀ x v, rd_entry0_sat_l(x,v,g) ↔ x ∈ X ∧
      ∃ y, rd_entry0_sat_l(x,y,i) ∧ rd_entry0_sat_l(y,v,f)⟫ using I
  case value =>
    intro n hn
    obtain ⟨i,_,ni⟩ := table.2.1 n hn
    obtain ⟨f,_,nf⟩ := ranks.2.1 n hn
    obtain ⟨g,fg,read⟩ := ZF.exists_compositionFunction Z I
      (fn0_function_l K (maps n i ni)) (fn0_function_l K (vals n f nf))
    refine ⟨g,(pool g).mpr fg,⟨i,f,ni,nf,fn0_of_function_l K fg,read⟩,?_⟩
    rintro g' ⟨j,h,nj,nh,fg',read'⟩
    obtain rfl := unique_edge table ni nj
    obtain rfl := unique_edge ranks nf nh
    exact fg.1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K fg').1.1
      (fun x v => (read x v).trans (read' x v).symm)
  have fn := fn0_of_function_l K ff
  refine ⟨B',F',fn,fun _ g ng => fn0_of_function_l K ((pool g).mp (fn.bound_l ng).2),?_⟩
  intro n i f g ni nf ng x y xy v
  obtain ⟨_,j,h,nj,nh,_,read⟩ := (law n g).mp ng
  obtain rfl := unique_edge table ni nj
  obtain rfl := unique_edge ranks nf nh
  refine (read x v).trans ⟨?_,fun yv => ⟨((maps _ _ ni).bound_l xy).1,y,xy,yv⟩⟩
  rintro ⟨_,t,xt,tv⟩
  exact unique_edge (maps _ _ ni) xt xy ▸ tv

include Z in
/-- Retractions are total even on unused points of the new support. -/
theorem support_retractions {a₀ : M.Domain} (ha : M.mem a₀ X)
    (table : Fn0_d (M := M) w C H)
    (inj : ∀ n i, Rd_entry_d (M := M) n i H → M.IsSetInjectionFromTo I i X Y) :
    ∃ D J, Fn0_d (M := M) w D J ∧
      (∀ n j, Rd_entry_d (M := M) n j J → Fn0_d (M := M) Y X j) ∧
      ∀ n i j, Rd_entry_d (M := M) n i H → Rd_entry_d (M := M) n j J →
        ∀ a y, Rd_entry_d (M := M) a y i → Rd_entry_d (M := M) y a j := by
  let K := ZF.modelsKP Z
  obtain ⟨D,pool⟩ := ZF.exists_functionSpace Z I Y X
  obtainₛ (point) J,fj,law := ⟪n ∈ w ↦ j ∈ D | ∃ i, rd_entry0_sat_l(n,i,H) ∧ fn0_sat_l(Y,X,j) ∧
    ∀ y a, rd_entry0_sat_l(y,a,j) ↔ y ∈ Y ∧
      (rd_entry0_sat_l(a,y,i) ∨ (a = a₀ ∧ ∀ b, ¬ rd_entry0_sat_l(b,y,i)))⟫ using I
  case value =>
    intro n hn
    obtain ⟨i,_,ni⟩ := table.2.1 n hn
    have hi := inj n i ni
    obtainₛ (point) j,gj,read := ⟪y ∈ Y ↦ a ∈ X |
      rd_entry0_sat_l(a,y,i) ∨ (a = a₀ ∧ ∀ b, ¬ rd_entry0_sat_l(b,y,i))⟫ using I
    case value =>
      intro y _
      by_cases h : ∃ a, Rd_entry_d (M := M) a y i
      · obtain ⟨a,ay⟩ := h
        refine ⟨a,hi.1.input_mem_of_pairMember ay,.inl ay,?_⟩
        rintro b (by' | ⟨_,no⟩)
        · exact hi.2 a b y ay by'
        · exact (no a ay).elim
      · have no b (by' : Rd_entry_d (M := M) b y i) := h ⟨b,by'⟩
        refine ⟨a₀,ha,.inr ⟨rfl,no⟩,?_⟩
        rintro b (by' | ⟨rfl,_⟩)
        · exact (no b by').elim
        · rfl
    refine ⟨j,(pool j).mpr gj,⟨i,ni,fn0_of_function_l K gj,read⟩,?_⟩
    rintro j' ⟨i',ni',gj',read'⟩
    obtain rfl := unique_edge table ni ni'
    exact gj.1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K gj').1.1
      (fun y a => (read y a).trans (read' y a).symm)
  have fn := fn0_of_function_l K fj
  refine ⟨D,J,fn,fun _ j nj => fn0_of_function_l K ((pool j).mp (fn.bound_l nj).2),?_⟩
  intro n i j ni nj a y ay
  obtain ⟨_,i',ni',_,read⟩ := (law n j).mp nj
  obtain rfl := unique_edge table ni ni'
  exact (read y a).mpr ⟨((fn0_of_function_l K (inj _ _ ni).1).bound_l ay).2,.inl ay⟩

#print axioms support_retractions
#print axioms compose_rank_tables

include Z in
/-- The same real has a descending rank witness before and after the
nodewise embeddings. No external choice of an infinite rank sequence. -/
theorem badBranch_iff_push {S S' : M.Domain}
    (hw : M.IsOmega w)
    (fp : Fn0_d (M := M) X X p) (fq : Fn0_d (M := M) Y Y q)
    (table : Fn0_d (M := M) w C H)
    (inj : ∀ n i, Rd_entry_d (M := M) n i H → M.IsSetInjectionFromTo I i X Y)
    (comm : ∀ n m i j, Rd_entry_d (M := M) n i H → Rd_entry_d (M := M) m j H →
      Step (M := M) Q x n m → Intertwines (M := M) p q i j)
    (fg : Fn0_d (M := M) w S G) (fg' : Fn0_d (M := M) w S' G')
    (good : ∀ n μ, Rd_entry_d (M := M) n μ G → FilterZF.Maximal_d (ℳ := M) X μ)
    (push : ∀ n i μ ν, Rd_entry_d (M := M) n i H → Rd_entry_d (M := M) n μ G →
      Rd_entry_d (M := M) n ν G' → Ed_push_d X Y μ i ν) :
    BadBranch (M := M) w X Q p G x ↔ BadBranch (M := M) w Y Q q G' x := by
  have maps n i ni := fn0_of_function_l (ZF.modelsKP Z) (inj n i ni).1
  constructor
  · rintro ⟨θ,U,L,ord,fn,values,drops⟩
    obtain ⟨z,_,hz⟩ := hw.1.1
    obtain ⟨μ₀,_,zμ⟩ := fg.2.1 z hz
    have u := good z μ₀ zμ
    obtain ⟨a₀,ha⟩ := u.2.1 X u.1.2.1
    obtain ⟨_,J,fj,rows,rev⟩ := support_retractions Z ha table inj
    obtain ⟨U',L',fn',values',match'⟩ := compose_rank_tables Z fj fn rows
      (fun n f nf => values n (fn.bound_l nf).1 f nf)
    have equal {n i f g} (ni : Rd_entry_d (M := M) n i H)
        (nf : Rd_entry_d (M := M) n f L) (ng : Rd_entry_d (M := M) n g L') :
        SameRanks (M := M) i f g := by
      obtain ⟨j,_,nj⟩ := fj.2.1 n (fn.bound_l nf).1
      exact fun a y ay v => (match' n j f g nj nf ng y a (rev n i j ni nj a y ay) v).symm
    refine ⟨θ,U',L',ord,fn',fun n _ => values' n,?_⟩
    intro n hn m hm step f' h' ν nf' mh' mν
    obtain ⟨i,_,ni⟩ := table.2.1 n hn
    obtain ⟨j,_,mj⟩ := table.2.1 m hm
    obtain ⟨f,_,nf⟩ := fn.2.1 n hn
    obtain ⟨h,_,mh⟩ := fn.2.1 m hm
    obtain ⟨μ,_,mμ⟩ := fg.2.1 m hm
    exact (drops_iff_push Z (good m μ mμ) fp fq (maps n i ni) (maps m j mj)
      (comm n m i j ni mj step) (push m j μ ν mj mμ mν)
      (equal ni nf nf') (equal mj mh mh')).mp (drops n hn m hm step f h μ nf mh mμ)
  · rintro ⟨θ,U,L,ord,fn,values,drops⟩
    obtain ⟨U',L',fn',values',match'⟩ := compose_rank_tables Z table fn maps
      (fun n f nf => values n (fn.bound_l nf).1 f nf)
    refine ⟨θ,U',L',ord,fn',fun n _ => values' n,?_⟩
    intro n hn m hm step f h μ nf mh mμ
    obtain ⟨i,_,ni⟩ := table.2.1 n hn
    obtain ⟨j,_,mj⟩ := table.2.1 m hm
    obtain ⟨f',_,nf'⟩ := fn.2.1 n hn
    obtain ⟨h',_,mh'⟩ := fn.2.1 m hm
    obtain ⟨ν,_,mν⟩ := fg'.2.1 m hm
    exact (drops_iff_push Z (good m μ mμ) fp fq (maps n i ni) (maps m j mj)
      (comm n m i j ni mj step) (push m j μ ν mj mμ mν)
      (match' n i f' f ni nf' nf) (match' m j h' h mj mh' mh)).mpr
      (drops n hn m hm step f' h' ν nf' mh' mν)

#print axioms badBranch_iff_push

include Z in
/-- Push the whole measure system along the indexed injections, including
the internal graph of ultrafilters and the rejection test. -/
theorem RepresentsOn.push {R A T : M.Domain}
    (rep : RepresentsOn (M := M) w R A T X p Q)
    (hw : M.IsOmega w)
    (fp : Fn0_d (M := M) X X p) (fq : Fn0_d (M := M) Y Y q)
    (table : Fn0_d (M := M) w C H)
    (inj : ∀ n i, Rd_entry_d (M := M) n i H → M.IsSetInjectionFromTo I i X Y)
    (comm : ∀ x, M.mem x R → ∀ n m i j,
      Rd_entry_d (M := M) n i H → Rd_entry_d (M := M) m j H →
      Step (M := M) Q x n m → Intertwines (M := M) p q i j) :
    RepresentsOn (M := M) w R A T Y q Q := by
  obtain ⟨S,G,fg,good,proj,test⟩ := rep
  have maps n i ni := fn0_of_function_l (ZF.modelsKP Z) (inj n i ni).1
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z Y
  obtain ⟨S',bound⟩ := ZF.exists_powerSet Z P
  obtainₛ (point) G',fn,law := ⟪n ∈ w ↦ ν ∈ S' | ∃ i μ,
    rd_entry0_sat_l(n,i,H) ∧ rd_entry0_sat_l(n,μ,G) ∧
    ∀ A, A ∈ ν ↔ A ⊆ Y ∧ ∃ B ∈ μ, ∀ a, a ∈ B ↔ a ∈ X ∧
      ∃ b ∈ A, rd_entry0_sat_l(a,b,i)⟫ using I
  case value =>
    intro n hn
    obtain ⟨i,_,ni⟩ := table.2.1 n hn
    obtain ⟨μ,_,nμ⟩ := fg.2.1 n hn
    obtain ⟨ν,push,u⟩ := ed_push_measure_l Z (good n μ nμ).1 (maps n i ni)
    refine ⟨ν,(bound ν).mpr (fun A ha => (pow A).mpr (u.1.1 A ha)),⟨i,μ,ni,nμ,push⟩,?_⟩
    rintro ν' ⟨j,ρ,nj,nρ,push'⟩
    obtain rfl := unique_edge table ni nj
    obtain rfl := unique_edge fg nμ nρ
    exact Z.1.eq_of_same_members _ _ (fun A => (push A).trans (push' A).symm)
  have fg' := fn0_of_function_l (ZF.modelsKP Z) fn
  have push n i μ ν (ni : Rd_entry_d (M := M) n i H)
      (nμ : Rd_entry_d (M := M) n μ G) (nν : Rd_entry_d (M := M) n ν G') :
      Ed_push_d X Y μ i ν := by
    obtain ⟨_,j,ρ,nj,nρ,h⟩ := (law n ν).mp nν
    obtain rfl := unique_edge table ni nj
    obtain rfl := unique_edge fg nμ nρ
    exact h
  refine ⟨S',G',fg',?_,?_,?_⟩
  · intro n ν nν
    obtain ⟨_,i,μ,ni,nμ,h⟩ := (law n ν).mp nν
    obtain ⟨u,c⟩ := good n μ nμ
    obtain ⟨ν',p',u'⟩ := ed_push_measure_l Z u (maps n i ni)
    have eq := Z.1.eq_of_same_members ν' ν (fun A => (p' A).trans (h A).symm)
    exact ⟨eq ▸ u',completeOn_pushforward Z u.1 c (maps n i ni) h⟩
  · intro x hx n m ν σ nν mσ step
    obtain ⟨_,i,μ,ni,nμ,h⟩ := (law n ν).mp nν
    obtain ⟨_,j,ρ,mj,mρ,k⟩ := (law m σ).mp mσ
    exact projects_of_intertwine (proj x hx n m μ ρ nμ mρ step)
      (comm x hx n m i j ni mj step) (Ed_push_d.toProjects h)
      (push_large_image Z (good m ρ mρ).1 (maps m j mj) k)
  · intro x hx
    exact (test x hx).trans (not_congr (badBranch_iff_push Z hw fp fq table inj
      (comm x hx) fg fg' (fun n μ h => (good n μ h).1) push))

#print axioms RepresentsOn.push

include Z in
theorem RepresentsOn.conjugate {R A T i : M.Domain}
    (rep : RepresentsOn (M := M) w R A T X p Q) (hw : M.IsOmega w)
    (fp : Fn0_d (M := M) X X p) (bij : M.IsSetBijectionFromTo I i X Y) :
    ∃ q, Fn0_d (M := M) Y Y q ∧ RepresentsOn (M := M) w R A T Y q Q := by
  let K := ZF.modelsKP Z
  obtain ⟨j,inv,rev⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  obtain ⟨r,fr,read⟩ := ZF.exists_compositionFunction Z I inv.1.1 (fn0_function_l K fp)
  obtain ⟨q,fq,law⟩ := ZF.exists_compositionFunction Z I fr bij.1.1
  have comm : Intertwines (M := M) p q i i := by
    intro b a ba y z by' az
    have hy := bij.1.1.output_mem_of_pairMember by'
    exact (law y z).mpr ⟨hy,a,(read y a).mpr ⟨hy,b,(rev y b).mpr by',ba⟩,az⟩
  obtain ⟨U,pool⟩ := ZF.exists_functionSpace Z I X Y
  obtainₛ (point) maps,fn,graph := ⟪n ∈ w ↦ h ∈ U | h = i⟫ using I
  case bound => exact fun _ _ _ eq => eq.symm ▸ (pool i).mpr bij.1.1
  refine ⟨q,fn0_of_function_l K fq,rep.push Z hw fp (fn0_of_function_l K fq)
    (fn0_of_function_l K fn) ?_ ?_⟩
  · intro n h nh
    obtain rfl := ((graph n h).mp nh).2
    exact bij.1
  · intro x _ n m h k nh mk _
    rw [((graph n h).mp nh).2,((graph m k).mp mk).2]
    exact comm

#print axioms RepresentsOn.conjugate
end UltimateL.Sealing.Measure
