<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# Quality of Service

## Three Traffic Classes

> **IMPLEMENTED** — QoS arbitration is built into `delta_mesh_cell`. The design is per the delta mesh design spec dated 2026-10-13 (`docs/superpowers/specs/2026-10-13-delta-mesh-design.md`).

Delta's mesh defines 3 QoS classes:

- **Class 0 — config/control** — strictly highest at every output port. A sustained class-0 load starves the other classes.
- **Class 1 — latency** — interactive or latency-sensitive traffic.
- **Class 2 — bulk** — throughput traffic that can tolerate delay.

This split mirrors the control/data-plane priority split common in NPU practice.

## Strict Priority With Aging

Every output port serves class 0 first, then latency over bulk. To prevent starvation, a head that has waited longer than the build parameter `AGING_LIMIT` is promoted above heads that have not.

Aging alone is not enough for class 2 under heavy latency load. A bulk minimum reservation grants bulk once it has waited close to that limit.

> **PROPOSED 2027-01-01:** replace aging and the reservation with strict priority
> up to a wait threshold, then one weighted round. See the MAS chapter QoS
> Mechanisms.

## Non-Interference

Classes share the per-port, per-VC input FIFOs; the VC is chosen by the head flit, independently of the class. Class separation is in arbitration and routing only, so a saturated class can still delay another that shares a buffer.

## Per-Class Routes

The routing table is keyed by `(destination, QoS class)`, so each class can follow an independent route to the same destination. Latency class might take a low-contention path while bulk class takes the shortest physical path.

## Within-Class Fairness

Per-flow weighted round-robin or deficit round-robin within a class is a known enhancement. It is deferred until a user needs it; the current design provides class isolation and class-level fairness only.
